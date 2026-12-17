"""Read lossless capsule parts whose individual files fit GitHub's size limit."""
import hashlib
from pathlib import Path
import tempfile
from scripts.bench.fetch_raw import resolve
from scripts.bench.groebner_capsule import Capsule
from scripts.bench.groebner_json import loads

MAX_PART_BYTES=95*1024**2

def valid_digest(value):
    return isinstance(value,str)and len(value)==64 and all(c in "0123456789abcdef"for c in value)


def load_capsule(path: Path):
    if path.suffix!='.json':return Capsule(path)
    raw=resolve(path).read_bytes();index=loads(raw.decode())
    if not isinstance(index,dict)or type(index.get('format'))is not int or index['format']!=1 or not isinstance(index.get('parts'),list)or not index['parts']:
        raise ValueError('invalid capsule parts index')
    if type(index.get('bytes'))is not int or index['bytes']<=0 or not valid_digest(index.get('sha256')):
        raise ValueError('invalid capsule stream identity')
    total=hashlib.sha256();size=0
    with tempfile.TemporaryDirectory(prefix='f4-capsule-')as directory:
        joined=Path(directory)/'joined.tar.xz'
        with joined.open('wb')as output:
            for part in index['parts']:
                if not isinstance(part,dict)or not {'file','bytes','sha256'}<=part.keys()or not valid_digest(part.get('sha256')):
                    raise ValueError('invalid capsule part identity')
                name=part['file'];expected=part['bytes']
                if not isinstance(name,str)or name in['.','..']or '/'in name or '\\'in name or not name:
                    raise ValueError('capsule part must be a basename')
                if type(expected)is not int or not 0<expected<=MAX_PART_BYTES:
                    raise ValueError('invalid capsule part size')
                source=resolve(path.parent/name)
                if source.is_symlink()or not source.is_file()or source.stat().st_size!=expected:
                    raise ValueError('capsule part is missing or has wrong size')
                digest=hashlib.sha256();count=0
                with source.open('rb')as stream:
                    while data:=stream.read(1024**2):
                        count+=len(data)
                        if count>expected:raise ValueError('capsule part grew while reading')
                        digest.update(data);total.update(data);output.write(data)
                if count!=expected or digest.hexdigest()!=part['sha256']:
                    raise ValueError('capsule part digest differs')
                size+=count
        if size!=index['bytes']or total.hexdigest()!=index['sha256']:
            raise ValueError('assembled capsule digest differs')
        result=Capsule(joined)
    result.path=path
    result.index_sha256=hashlib.sha256(raw).hexdigest()
    return result
