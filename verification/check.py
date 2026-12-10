"""Validate the joint-moments source bundle without running Lean."""
from pathlib import Path
import json, hashlib, re, tomllib
from lean_lex import spans, tokens, token_hash, self_test
if not __debug__:
    raise SystemExit("Run Python without optimization.")
ROOT = Path(__file__).resolve().parents[1]
def load(name): return json.loads((ROOT/name).read_text())
def validate():
    self_test()
    expected = {}
    for line in (ROOT/'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT/name
        assert path.resolve().is_relative_to(ROOT) and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file()
              and not any(x in {'.git','.lake','__pycache__'} for x in p.relative_to(ROOT).parts)}
    assert actual == set(expected)|{'verification/files.sha256'}
    assert not (ROOT/'.github').exists()
    sources = load('verification/lean-sources.json')
    assert set(sources) == {n for n in actual if n.endswith('.lean')}
    holes = []
    for rel, info in sources.items():
        text = (ROOT/rel).read_text()
        assert token_hash(text) == info['executable_token_sha256'], rel
        assert hashlib.sha256(text.encode()).hexdigest() == info['sha256'], rel
        holes += [(rel, word) for kind, word in spans(text) if kind == 'identifier'
                  and word in {'sorry', 'admit', 'sorryAx', 'axiom'}]
    assert holes == [('comparators/Challenge.lean','sorry')]*15, holes
    ledger = load('verification/statements.json')['statements']
    names = [s['declaration'] for s in ledger]
    challenge = (ROOT/'comparators/Challenge.lean').read_text()
    for statement in ledger:
        name = statement['declaration'].rsplit('.',1)[1]
        start = re.search(r'(?m)^theorem '+re.escape(name)+r'\s*:', challenge).start()
        end = challenge.index(':=\n  by sorry',start)
        assert token_hash(challenge[start:end].rstrip()) == statement['signature_token_sha256']
        assert token_hash(statement['signature']) == statement['signature_token_sha256']
        solution=(ROOT/'comparators/Solution.lean').read_text()
        solution_start=re.search(r'(?m)^theorem '+re.escape(name)+r'\s*:',solution).start()
        signature_tokens=tokens(statement['signature'])
        assert tokens(solution[solution_start:])[:len(signature_tokens)] == signature_tokens, name
    for config in ['comparators/comparator.json','comparators/comparator-independent.json']:
        c=load(config)
        assert c['theorem_names']==names and not c['definition_names']
        assert set(c['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
    # Existing build artifacts may only resolve inside this checkout.
    for config in [ROOT/'lakefile.toml', *ROOT.glob('vendor/**/lakefile.toml')]:
        base=config.parent
        paths=[base/'.lake', base/'.lake/build', base/'.lake/packages']
        if (base/'.lake/packages').is_dir():
            paths += list((base/'.lake/packages').iterdir())
        for path in paths:
            assert not path.exists() or path.resolve().is_relative_to(ROOT), path
    public = {p['name']:p['rev'] for p in load('lake-manifest.json')['packages'] if p['type']=='git'}
    modules = set()
    configs = [ROOT/'lakefile.toml', *ROOT.glob('vendor/**/lakefile.toml')]
    for config in configs:
        data=tomllib.loads(config.read_text())
        for lib in data.get('lean_lib',[]):
            base=config.parent/lib.get('srcDir','.')
            root=base/lib['name'].replace('.','/')
            assert root.with_suffix('.lean').exists() or root.is_dir(), (config,root)
            files=([root.with_suffix('.lean')] if root.with_suffix('.lean').exists() else []) + (list(root.rglob('*.lean')) if root.is_dir() else [])
            for f in files: modules.add(f.relative_to(base).as_posix().removesuffix('.lean').replace('/','.'))
        for dep in data.get('require',[]):
            if 'path' in dep:
                loc=(config.parent/dep['path']).resolve()
                assert loc.is_relative_to(ROOT/'vendor') and (loc/'lakefile.toml').is_file(), loc
            else: assert dep['rev']==public[dep['name']], dep
    for lock in [ROOT/'lake-manifest.json',*ROOT.glob('vendor/**/lake-manifest.json')]:
        for p in json.loads(lock.read_text())['packages']:
            if p['type']=='path':
                loc=(lock.parent/p['dir']).resolve()
                assert loc.is_relative_to(ROOT/'vendor') and (loc/'lakefile.toml').exists(), p
            else:
                assert p['rev']==public[p['name']] and re.fullmatch('[0-9a-f]{40}',p['rev']), p
                assert p['url'].split('/')[3] in {'leanprover','leanprover-community'}, p
    external=set(load('verification/source.json')['external_module_names'])
    for name in sources:
        text=''.join(s for k,s in spans((ROOT/name).read_text()) if k!='comment')
        for imp in re.findall(r'(?m)^(?:public )?(?:meta )?import (?:all )?([\w.]+)',text):
            assert imp in modules or imp in external, (name,imp)
    # Check release documentation, excluding downloaded dependency caches.
    for f in (ROOT/name for name in sorted(actual) if name.endswith('.md')):
        for target in re.findall(r'\]\(([^)]+)\)', f.read_text()):
            if '://' in target or target.startswith('#'): continue
            assert (f.parent/target.split('#')[0]).exists(), (f,target)
    print(f'PASS inventory and hashes: {len(expected)} files')
    print(f'PASS Lean token contracts: {len(sources)} files')
    print('PASS 15 statements and designated challenge placeholders')
    print('PASS local companion resolution, exact public pins and import availability')
    print('PASS documentation links and absence of automation directory')
if __name__=='__main__': validate()
