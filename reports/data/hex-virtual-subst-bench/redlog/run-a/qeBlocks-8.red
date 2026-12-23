off nat$ load_package redlog$ rlset ofsf$
lisp setq(hext0, time())$
hexr := rlqe(ex(x0, ex(x1, ex(x2, ex(x3, ex(x4, ex(x5, ex(x6, ex(x7, ((x0^2 - 1 < 0) and (x1^2 - 2 < 0) and (x2^2 - 3 < 0) and (x3^2 - 4 < 0) and (x4^2 - 5 < 0) and (x5^2 - 6 < 0) and (x6^2 - 7 < 0) and (x7^2 - 8 < 0)))))))))))$
lisp setq(hext1, time())$
lisp prin2t list("@@T", difference(hext1, hext0))$
write "@@N ", rlatnum hexr$
write "@@R ", hexr$
quit$
