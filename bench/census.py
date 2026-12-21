"""Measure every non-internal name in a fixed export, grouped by namespace."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import sys
from antt2lean.export import Export
from antt2lean.translate import translate
from .sweep import DEFAULT
from .features import inventory

OK = ('definition','structure','inductive','proof_term','reproved')


def counts(rows):
    c = Counter(r['status'] for r in rows)
    return dict(total=len(rows), accepted=sum(c[k] for k in OK), **c)


def main():
    e = Export.read(sys.argv[1])
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    groups = defaultdict(list)
    for n in e.items:
        if '@' not in n:
            groups[n.rpartition('.')[0]].append(n)
    meta = dict(sha256=e.digest, build=e.build, clean=bool(e.clean),
                all_items=len(e.items), namespaces=len(groups),
                noninternal=sum(map(len,groups.values())))
    print('population', json.dumps(meta), flush=True)
    cohorts = {'development': [], 'other': []}
    details = {}
    for i, (ns, names) in enumerate(sorted(groups.items())):
        which = 'development' if ns in DEFAULT else 'other'
        src, rows = translate(e,names,timeout=600)
        (out / f'{i}.lean').write_text(src)
        details[ns] = dict(file=f'{i}.lean', cohort=which,
                           lean_sha256=sha256(src.encode()).hexdigest(), **counts(rows))
        cohorts[which].extend(rows)
        if len(rows) >= 10:
            print(ns, counts(rows),flush=True)
    total = cohorts['development'] + cohorts['other']
    for label,rows in [*cohorts.items(), ('combined',total)]:
        meta[label] = counts(rows)
        print(label,json.dumps(meta[label]),flush=True)
    assert len(total)==meta['noninternal']
    meta['complete_namespaces'] = sum(d['total']==d['accepted'] for d in details.values())
    meta['with_success'] = sum(d['accepted']>0 for d in details.values())
    meta['failure_reasons'] = Counter(r['reason'].splitlines()[0][:120] for r in total if r.get('reason')).most_common(15)
    print('summary',json.dumps(meta),flush=True)
    for file,data in [('summary',meta),('namespaces',details),('rows',total),('features',inventory(e,total))]:
        (out/(file+'.json')).write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n')


if __name__ == '__main__':
    main()
