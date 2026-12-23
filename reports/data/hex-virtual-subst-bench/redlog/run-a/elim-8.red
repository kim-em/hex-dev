off nat$ load_package redlog$ rlset ofsf$
lisp setq(hext0, time())$
hexr := rlqe(ex(x1, ((x1 - 1*x0 > 0) and (x1 - 2*x0 > 0) and (x1 - 3*x0 > 0) and (x1 - 4*x0 > 0) and (x1 - 5*x0 > 0) and (x1 - 6*x0 > 0) and (x1 - 7*x0 > 0) and (x1 - 8*x0 > 0))))$
lisp setq(hext1, time())$
lisp prin2t list("@@T", difference(hext1, hext0))$
write "@@N ", rlatnum hexr$
write "@@R ", hexr$
quit$
