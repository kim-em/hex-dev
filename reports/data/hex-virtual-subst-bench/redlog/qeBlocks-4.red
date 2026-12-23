off nat$ load_package redlog$ rlset ofsf$
lisp setq(hext0, time())$
hexr := rlqe(ex(x0, ex(x1, ex(x2, ex(x3, ((x0^2 - 1 < 0) and (x1^2 - 2 < 0) and (x2^2 - 3 < 0) and (x3^2 - 4 < 0)))))))$
lisp setq(hext1, time())$
lisp prin2t list("@@T", difference(hext1, hext0))$
write "@@N ", rlatnum hexr$
write "@@R ", hexr$
quit$
