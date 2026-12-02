import tempfile
import unittest
from pathlib import Path

import numpy as np

from friedman.tables_io import load_tables, same, save_tables


class TestTablesIO(unittest.TestCase):
    def test_round_trip(self):
        # the shapes the base-10 tables use: tuple keys, None inside keys, nested dicts in a
        # non-sorted order, ints past 64 bits, arrays of several dtypes
        T = dict(P=3, pieces=[(0, 1), (0, 2)], cnt={'y': {(0, 2): 5, (0, 1): 7}},
                 CUY={((0, 0, 0, 1), None, (1, 4)): 2, ((0, 0, 0, 1), (0, 1), None): 1},
                 W={((0, 2), (0, 1)): 369167529358975874, ((0, 1), (0, 1)): 2 ** 70},
                 I={'x': np.arange(4, dtype=np.int64).reshape(2, 2)},
                 BP=np.ones((2, 2, 3), np.int32), name='tables', flag=None)
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / 't.npz'
            save_tables(T, f)
            back = load_tables(f)
        self.assertTrue(same(T, back))
        self.assertEqual(list(back['cnt']['y']), [(0, 2), (0, 1)])
        self.assertIs(type(back['pieces'][0]), tuple)

    def test_same_sees_differences(self):
        self.assertFalse(same({'a': 1, 'b': 2}, {'b': 2, 'a': 1}))
        self.assertFalse(same((1, 2), [1, 2]))
        self.assertFalse(same(np.zeros(2, np.int32), np.zeros(2, np.int64)))


if __name__ == '__main__':
    unittest.main()
