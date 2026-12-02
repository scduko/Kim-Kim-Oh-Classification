"""Wrap the lines of a Lean file at 100 characters.

Used by the generators of the per-lattice modules (`scripts/classification/`) on their output, and
by hand on the other modules: `python3 -I scripts/leanfmt.py FILE.lean...` rewrites the files in
place (`--check` only lists the files that would change).

Scope. Every module of the classification and of the criteria is a fixed point, except five
generated data modules whose generators write long data rows: `Genus/KimOh9Data.lean`,
`Genus/KimOh9LocalDefs.lean`, `Genus/TwoAdic6Data.lean`, `Genus/TwoAdicData.lean` and
`UniversalityCriteria/Data.lean`. They are left as generated, since the committed files are what
the generators reproduce byte for byte. The modules of Theorem 1.2 are as in the first release.

Code lines are broken at a space outside string literals, never next to `<;>`, after `fun`, `←` or a
binder symbol, between `:=` and `by`, inside an inline `by` block (other than one after `:=`: its
tactics would end up left of their column), and after `;` only inside brackets (a matrix row, not a
tactic sequence). Preferred breaks, at the least bracket depth: after `:= by` (the tactic block on
the next line, indented 2 more than its tactic), after `:=`, after a matrix row, after a comma.
Continuation lines are indented like the line's existing continuation lines (those below it, or the
line itself when it continues the previous line, but never a tactic after a bullet or a block
opener), or 4 more than the line (2 after the `:=` of a declaration). Comment and docstring lines
are broken between words, outside backticks, with list items continued under their text.
"""
import re
import sys

WIDTH = 100
NO_BREAK_AFTER = {'by', 'fun', 'λ', '←', '∀', '∃', '∃!', '@', '·', '<;>', 'at', 'with', 'from', 'show',
                  '|', '⟨', '(', '[', '{', '!![', '=>', '^'}
REL = {'=', '≠', '→', '↔', '∧', '∨', '≤', '<', '≥', '>', '∣', '∈', '∉', '⊆'}
OPS = REL | {'+', '-', '*', '•', '⬝ᵥ', '*ᵥ', '^'}
NO_BREAK_BEFORE = {'<;>', ':=', ',', ')', ']', '}', '⟩', '=>', '|', ';'} | OPS
DECL = re.compile(r'(@\[[^\]]*\] )?((private|protected|noncomputable) )*'
                  r'(theorem|lemma|def|abbrev|instance|structure|example)\b')


def _code_breaks(line):
    """Candidate break positions (spaces) of a code line: `(i, depth, kind)`."""
    out, stack, in_str = [], [], False
    scopes = []   # bracket depths of the inline `by` blocks open at this point: no breaks inside
    i = 0
    first_tok_end = len(line) - len(line.lstrip(' '))
    first_tok_end = line.find(' ', first_tok_end) if line.find(' ', first_tok_end) >= 0 else len(line)
    while i < len(line):
        c = line[i]
        if in_str:
            if c == '\\':
                i += 2
                continue
            if c == '"':
                in_str = False
        elif c == '"':
            in_str = True
        elif line.startswith('--', i):
            break
        elif line.startswith('!![', i):
            stack.append('m')
            i += 3
            continue
        elif c in '([{⟨':
            stack.append(c)
        elif c in ')]}⟩':
            if stack:
                stack.pop()
            scopes = [d for d in scopes if d <= len(stack)]
        elif c == ',' and scopes and scopes[-1] == len(stack):
            scopes.pop()   # a comma ends the tactic block (`⟨by simp, by ring⟩`)
        elif line.startswith('by', i) and (i == 0 or line[i - 1] in ' (⟨[') and line[i + 2:i + 3] in ('', ' '):
            rest = line[i + 2:].strip()
            prev = line[:i].rstrip().split(' ')[-1]
            if rest and not rest.startswith('--') and not (prev == ':=' and not stack):
                scopes.append(len(stack))
        elif c == ' ' and i > first_tok_end and any(len(stack) >= d for d in scopes):
            pass
        elif c == ' ' and i > first_tok_end:
            before = line[:i].split(' ')[-1]
            after = line[i + 1:].split(' ')[0]
            prev = line[:i].split(' ')[-2] if line[:i].count(' ') >= 1 else ''
            if before == 'by' and prev == ':=' and not stack and after != '--':
                # `... := by tac` → `... := by` / `tac` (a tactic block, indented 2 more)
                out.append((i, 0, 5))
            elif before == ':=' and after == 'by':
                pass
            elif before == '' or after == '' or before in NO_BREAK_AFTER or after in NO_BREAK_BEFORE:
                pass
            elif before.endswith(';') and not (stack and stack[-1] == 'm'):
                pass
            else:
                if before == ':=':
                    kind = 4
                elif before.endswith(';'):
                    kind = 3
                elif before.endswith(','):
                    kind = 2
                elif before == ':' or before in REL:
                    kind = 1
                elif before in ('+', '-'):
                    kind = 0.6
                elif before in OPS:
                    kind = 0.3
                else:
                    kind = 0
                out.append((i, len(stack), kind))
        i += 1
    return out


def wrap_code(line, cont=None):
    indent = len(line) - len(line.lstrip(' '))
    if line.lstrip(' ').startswith('calc ') and len(line) > WIDTH:
        # `calc a = b := by tac` → `calc` / `a = b := by tac`, the first step indented like the
        # later ones: a tactic block on its own line must be right of the first step's column
        first = line.lstrip(' ')[5:].lstrip(' ')
        return [' ' * indent + 'calc'] + wrap_code(' ' * (indent + 2) + first)
    breaks = _code_breaks(line)       # bracket depths are those of the whole line
    pieces, start, col = [], 0, 0     # the current piece is ' ' * col + line[start:]
    while col + len(line) - start > WIDTH:
        lead = col if pieces else indent      # the indentation of the current piece
        # position in the current piece of the break at index i of the line: col + i - start
        cands = [(i, d, k) for i, d, k in breaks if i > start and lead + 12 <= col + i - start <= WIDTH]
        # avoid a very short last piece
        good = [c for c in cands if c[2] == 5 or len(line) - c[0] > 14 or len(line) - c[0] > WIDTH - indent - 8]
        cands = good or cands
        # avoid a very short first piece (`simp only` / `[...]`), except after `:=`
        far = [c for c in cands if c[2] >= 4 or c[0] - start >= 40]
        cands = far or cands
        if not cands:
            break
        dmin = min(d for _, d, _ in cands)
        top = [c for c in cands if c[1] == dmin]
        kmax = max(k for _, _, k in top)
        best = max(i for i, d, k in top if k == kmax)
        before = line[:best].split(' ')[-1]
        pieces.append((' ' * col + line[start:best].strip(' ')) if pieces else line[:best].rstrip())
        if kmax == 5:
            # the tactic block: 2 more than the tactic (or declaration) the line starts with
            body = line.lstrip(' ')
            while body.startswith('· '):
                body = body[2:]
            col = len(line) - len(body) + 2
        elif before == ':=' and DECL.match(line.lstrip(' ')) and len(pieces) == 1:
            col = indent + 2
        elif cont is not None:
            col = cont
        else:
            col = indent + 4
        start = best + 1
        while start < len(line) and line[start] == ' ':
            start += 1
    pieces.append(' ' * col + line[start:] if pieces else line)
    return pieces


def _prose_breaks(line):
    out, tick = [], False
    for i, c in enumerate(line):
        if c == '`':
            tick = not tick
        elif c == ' ' and not tick and i > 0 and line[i - 1] != ' ':
            out.append(i)
    return out


def wrap_prose(line, comment_prefix=''):
    stripped = line.lstrip(' ')
    indent = len(line) - len(stripped)
    head = ''
    if comment_prefix:
        head = comment_prefix
    m = re.match(r'(/--|/-!|--)?\s*([*-] |\d+\. )?', stripped)
    lead = indent
    if m and m.group(1) and m.group(1) in ('/--', '/-!'):
        lead = indent
    elif m and m.group(2):
        lead = indent + len(m.group(2))
    cont = ' ' * lead + head
    pieces, cur = [], line
    while len(cur) > WIDTH:
        start = len(cont) if pieces else indent + 4
        cands = [i for i in _prose_breaks(cur) if start < i <= WIDTH]
        if not cands:
            break
        cut = max(cands)
        pieces.append(cur[:cut].rstrip())
        cur = cont + cur[cut + 1:].lstrip(' ')
    pieces.append(cur)
    return pieces


OPENERS = ('by', ':=', '=>', 'where', 'then', 'else', 'do', 'fun', '·', 'with', '<;>', 'all_goals',
           'any_goals', 'try', 'repeat', 'first', 'focus', 'classical')


def _indent(l):
    return len(l) - len(l.lstrip(' '))


def wrap(text):
    lines = text.split('\n')
    out, in_comment = [], False
    for n, line in enumerate(lines):
        if in_comment:
            out.extend(wrap_prose(line))
            if '-/' in line:
                in_comment = False
            continue
        s = line.lstrip(' ')
        if s.startswith('/-'):
            out.extend(wrap_prose(line))
            in_comment = '-/' not in s[2:]
            continue
        if s.startswith('--'):
            out.extend(wrap_prose(line, comment_prefix='-- '))
            continue
        cont = None
        if len(line) > WIDTH:
            ind = _indent(line)
            prev = next((l for l in reversed(lines[:n]) if l.strip()), '')
            nxt = next((l for l in lines[n + 1:] if l.strip()), '')
            ends_open = line.rstrip().endswith(OPENERS)
            # a deeper next line continues this one: break to its column (always deeper than this
            # line, so a tactic's continuation is never read as the next tactic)
            eff = ind
            while line[eff:eff + 2] == '· ':
                eff += 2      # a bullet's tactics start after it
            if nxt and _indent(nxt) > eff and not ends_open and not nxt.lstrip().startswith('·'):
                cont = _indent(nxt)
            elif prev and ind > _indent(prev) and not prev.rstrip().endswith(OPENERS) \
                    and not prev.lstrip().startswith(('·', '/-', '--')) and not s.startswith('·'):
                # a continuation line of the previous line: keep its column (not after a bullet or
                # a block opener, whose next line is a tactic of its own)
                cont = ind
        out.extend(wrap_code(line, cont))
    return '\n'.join(out)


def main(argv):
    check = '--check' in argv
    files = [a for a in argv if not a.startswith('--')]
    changed = 0
    for f in files:
        t = open(f, encoding='utf-8').read()
        w = wrap(t)
        if w != t:
            changed += 1
            if check:
                print(f)
            else:
                open(f, 'w', encoding='utf-8').write(w)
    return 1 if check and changed else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
