"""usage: splice.py FILE MARKER TAILFILE -- replace everything from the line starting with MARKER
to the end of FILE by the contents of TAILFILE."""
import sys
p, marker, t = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(p, encoding='utf-8').read()
i = s.index(marker)
s = s[:i] + open(t, encoding='utf-8').read()
open(p, 'w', encoding='utf-8', newline='\n').write(s)
print('ok')
