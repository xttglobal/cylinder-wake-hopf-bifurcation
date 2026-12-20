"""Collect the checked chart records in canonical worker order."""
if not __debug__: raise RuntimeError("Use Python with assertions enabled")
import hashlib
from pathlib import Path
import sys
import circle_tables
import ring_tables

groups = {
    'central': [('inside', 0, 36), ('side', 36, 78),
                ('across', 78, 114), ('anchor', 114, 115)],
    'circles': [('orbit', 115, 126), ('cross', 126, 137)],
}


def records(group):
    folder = Path('proof')
    expected = [[h, name] for name, h in ring_tables.hashes().items()]
    circles = (group == 'circles')
    outputs = []
    for name, start, end in groups[group]:
        chunks = []
        for index in range(start, end):
            data = (folder / f'chart-{index}.txt').read_bytes()
            rows = data.decode('ascii').splitlines()
            assert rows[0] == 'suprema (100, 336, 5)'
            assert rows.count('END OK') == 1 + circles
            assert rows[-1] == ('BOTH OK' if circles else 'END OK')
            assert b'TIMING ONLY' not in data and data.endswith(b'\n')
            emitted = [w for w in map(str.split, rows) if len(w) == 2 and len(w[0]) == 64]
            assert emitted == expected * (1 + circles), index
            chunks.append(data)
        f = folder / f'{name}_a.log'
        f.write_bytes(b''.join(chunks))
        print(f, start, end, hashlib.sha256(f.read_bytes()).hexdigest())
        outputs.append(f)
    if circles:
        prices = folder / 'circles_a.txt'
        lines = []
        for f, orbit in zip(outputs, (True, False)):
            lines += circle_tables.extract('a', f.read_text().splitlines(True), orbit)
        prices.write_text(''.join(lines))
        circle_tables.main('a', *outputs, prices)


if __name__ == '__main__':
    records(*sys.argv[1:])
