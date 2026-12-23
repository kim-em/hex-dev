off nat$ load_package redlog$ rlset ofsf$
lisp setq(hext0, time())$
hexr := rlqe(ex(x0, ex(x1, ex(x2, ex(x3, ex(x4, ex(x5, ex(x6, ex(x7, ex(x8, ex(x9, ex(x10, ex(x11, ex(x12, ex(x13, ex(x14, ex(x15, ((x0 > 0) and (x1 - x0 > 0) and (x2 - x1 > 0) and (x3 - x2 > 0) and (x4 - x3 > 0) and (x5 - x4 > 0) and (x6 - x5 > 0) and (x7 - x6 > 0) and (x8 - x7 > 0) and (x9 - x8 > 0) and (x10 - x9 > 0) and (x11 - x10 > 0) and (x12 - x11 > 0) and (x13 - x12 > 0) and (x14 - x13 > 0) and (x15 - x14 > 0) and (1 - x15 > 0)))))))))))))))))))$
lisp setq(hext1, time())$
lisp prin2t list("@@T", difference(hext1, hext0))$
write "@@N ", rlatnum hexr$
write "@@R ", hexr$
quit$
