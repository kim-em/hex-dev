"""Reject altered printed packets, literal types, context fields and observations."""
import copy
import json
from pathlib import Path
import unittest
from scripts.oracle.real_closure_bytes import packet, parse, verify


class ByteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[2]/'conformance-fixtures/HexRealClosure/bytes.jsonl'
        cls.rows = [parse(line) for line in path.read_text().splitlines()]

    def test_actual_packets(self):
        self.assertEqual(verify(self.rows),5)

    def test_packet_mutations(self):
        mutations = [
            lambda d:d.pop(),
            lambda d:d.reverse(),
            lambda d:d[0].update(value_text='['),
            lambda d:d[0].update(value_text=d[0]['value_text'].replace('1 , 3','2 , 3')),
            lambda d:d[1]['value_json'][0].__setitem__(1,1),
            lambda d:d[2]['polynomial_json'][0][2].pop(),
            lambda d:d[3].update(sign=-1),
            lambda d:d[0].update(roundtrip=False),
            lambda d:d[1].update(reconstructed=False),
            lambda d:d[2].update(rejections=7),
            lambda d:d[4].update(unknown_rejected=False),
            lambda d:d[4].update(value_text=d[4]['value_text'].replace('17','18')),
        ]
        for i,mutate in enumerate(mutations):
            with self.subTest(mutation=i):
                rows = copy.deepcopy(self.rows)
                mutate(rows)
                with self.assertRaises(ValueError): verify(rows)
        for field in ['root','stage','unicode']:
            with self.subTest(coupled_change=field):
                rows = copy.deepcopy(self.rows)
                index = 4 if field == 'unicode' else 1
                value = rows[index]['value_json']
                if field == 'root': value[0][2][0][1][0][1] = 7
                elif field == 'stage': value[0][1] = 1
                else: value[0][0][0][1] = 18
                rows[index]['value_text'] = json.dumps(value,ensure_ascii=False)
                if field != 'unicode':
                    rows[index]['polynomial_json'][0] = copy.deepcopy(value[0])
                    rows[index]['polynomial_text'] = json.dumps(
                        rows[index]['polynomial_json'],ensure_ascii=False)
                reason = {
                    'root':'reducible selected predecessor changed',
                    'stage':'lost context stage or root',
                    'unicode':'Unicode or provider version changed',
                }[field]
                with self.assertRaisesRegex(ValueError,reason): verify(rows)

    def test_payload_values(self):
        for index,reason in [(1,'wrong reducible inverse payload'),
                             (2,'wrong nested root payload'),
                             (3,'wrong successive infinitesimal payload')]:
            with self.subTest(index=index):
                rows = copy.deepcopy(self.rows)
                value = rows[index]['value_json']
                value[1] = copy.deepcopy(rows[index]['polynomial_json'][1][-1])
                rows[index]['value_text'] = json.dumps(value)
                with self.assertRaisesRegex(ValueError,reason): verify(rows)

    def test_polynomial_binding_literal_types(self):
        rows = copy.deepcopy(self.rows)
        polynomial = rows[1]['polynomial_json']
        polynomial[0][2][0][2][1][1] = True
        rows[1]['polynomial_text'] = json.dumps(polynomial)
        with self.assertRaisesRegex(ValueError,'noninteger packet leaf'):
            verify(rows)

    def test_coupled_noninteger_binding_and_payload_leaves(self):
        for index,path in [(1,[0,2,0,2,1,1]), (1,[0,2,0,6,0]),
                           (2,[0,2,1,1,0,0,0]), (1,[1,1])]:
            for replacement in [True,None,{},'1']:
                with self.subTest(index=index,path=path,replacement=replacement):
                    rows = copy.deepcopy(self.rows)
                    value = rows[index]['value_json']
                    parent = value
                    for key in path[:-1]: parent = parent[key]
                    parent[path[-1]] = replacement
                    rows[index]['value_text'] = json.dumps(value)
                    rows[index]['polynomial_json'][0] = copy.deepcopy(value[0])
                    rows[index]['polynomial_text'] = json.dumps(rows[index]['polynomial_json'])
                    with self.assertRaisesRegex(ValueError,'noninteger packet leaf'):
                        verify(rows)

    def test_json_literal_types_and_duplicate_fields(self):
        with self.assertRaises(ValueError): packet('[[[],0,[]],[0,true,3]]',[[[],0,[]],[0,1,3]])
        for root in [False,True]:
            with self.subTest(coupled_boolean=root):
                rows = copy.deepcopy(self.rows)
                index = 1 if root else 0
                value = rows[index]['value_json']
                if root:
                    value[0][2][0][1][-1][1] = True
                    rows[index]['polynomial_json'][0] = copy.deepcopy(value[0])
                    rows[index]['polynomial_text'] = json.dumps(rows[index]['polynomial_json'])
                    reason = 'noninteger packet leaf'
                else:
                    value[1][1] = True
                    reason = 'noninteger packet leaf'
                rows[index]['value_text'] = json.dumps(value)
                with self.assertRaisesRegex(ValueError,reason): verify(rows)
        for text in ['1.0','1e2','NaN','{"case":"a","case":"b"}']:
            with self.subTest(text=text), self.assertRaises(ValueError): parse(text)


if __name__ == '__main__':
    unittest.main()
