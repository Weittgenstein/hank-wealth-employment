"""Prepare self-contained candidate sources using only the registered TeX inputs."""
from pathlib import Path
import re
import runpy
import sys

root = Path(__file__).resolve().parents[1]
manuscript = root / 'manuscript'
build = root / 'build'
plot = runpy.run_path(str(root / 'replication/figures.py'))['plot']
drawings = {'states': 'weights', 'distribution': 'assignment'}
inputs = re.compile(r'\\input\{([^}]+)\}')
citations = re.compile(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}')
keys = re.compile(r'\\bibitem\{([^}]+)\}')
families = {name: category for name, category in [('states', 'forecast'), ('distribution', 'budget')]
            if (manuscript / (name + '.tex')).is_file()}
assert families and all((manuscript / (name + '-online.tex')).is_file() for name in families)
candidates = tuple(f + suffix for f in families for suffix in ('', '-online'))


def assemble(name, *, reference=False):
    assert name in candidates
    family = name.removesuffix('-online')
    source_files = set()
    bibfile = '../build/' + name + '-refs.tex'

    def expand(item):
        if item == bibfile:
            return r'\input{' + bibfile + '}'
        if name in drawings and item == '../build/' + drawings[name] + '.tex':
            return plot(drawings[name])
        if item == '../build/table.tex':
            folder = root / 'replication/expected' if reference else build
            return (folder / 'table.tex').read_text().rstrip()
        assert re.fullmatch(r'[\w/-]+(?:\.tex)?', item), item
        path = manuscript / (item.removesuffix('.tex') + '.tex')
        assert path.resolve().is_relative_to(manuscript) and path not in source_files, path
        source_files.add(path)
        return inputs.sub(lambda m: expand(m[1]), path.read_text().rstrip())

    body = expand(name)
    assert inputs.findall(body) == [bibfile]
    entries = {}
    for category in ('common', families[family]):
        raw = (manuscript / ('refs-' + category + '.tex')).read_text()
        blocks = re.split(r'(?=\\bibitem\{)', raw)
        assert not blocks.pop(0).strip()
        for block in blocks:
            key, = keys.findall(block)
            assert key not in entries
            entries[key] = block.strip()
    used = {k.strip() for group in citations.findall(body) for k in group.split(',')}
    assert used and used <= entries.keys(), (name, used - entries.keys())
    refs = '\n\n'.join(sorted((entries[k] for k in used),
                              key=lambda s: keys.sub('', s).strip().casefold()))
    full = inputs.sub(lambda m: refs, body) + '\n'
    assert not inputs.search(full)
    return full, refs, {str(p.relative_to(root)) for p in source_files}


def prepare(name):
    full, refs, _ = assemble(name)
    build.mkdir(exist_ok=True)
    if name == 'states':
        # Reuse the typeset plot verbatim for the journal's vector artwork file.
        start = full.index(r'\setlength{\unitlength}')
        end = full.index(r'\end{picture}', start) + len(r'\end{picture}')
        picture = full[start:end]
        assert plot('weights') in picture
        (build / 'Figure_1.tex').write_text(r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[paperwidth=381pt,paperheight=194pt,margin=10pt]{geometry}
\usepackage{amsmath,amssymb}
\pagestyle{empty}
\begin{document}
\centering
""" + picture + '\n' + r'\end{document}' + '\n')
    if name in drawings:
        (build / (drawings[name] + '.tex')).write_text(plot(drawings[name]) + '\n')
    (build / (name + '-refs.tex')).write_text(refs + '\n')
    (build / (name + '.tex')).write_text(full)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions required')
    for edition in sys.argv[1:] or candidates:
        prepare(edition)
