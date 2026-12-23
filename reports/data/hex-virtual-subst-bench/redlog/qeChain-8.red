off nat$ load_package redlog$ rlset ofsf$
lisp setq(hext0, time())$
hexr := rlqe(ex(x0, ex(x1, ex(x2, ex(x3, ex(x4, ex(x5, ex(x6, ex(x7, ((x0 > 0) and (x1 - x0 > 0) and (x2 - x1 > 0) and (x3 - x2 > 0) and (x4 - x3 > 0) and (x5 - x4 > 0) and (x6 - x5 > 0) and (x7 - x6 > 0) and (1 - x7 > 0)))))))))))$
lisp setq(hext1, time())$
lisp prin2t list("@@T", difference(hext1, hext0))$
write "@@N ", rlatnum hexr$
write "@@R ", hexr$
quit$
