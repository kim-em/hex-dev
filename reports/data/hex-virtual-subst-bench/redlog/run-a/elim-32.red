off nat$ load_package redlog$ rlset ofsf$
lisp setq(hext0, time())$
hexr := rlqe(ex(x1, ((x1 - 1*x0 > 0) and (x1 - 2*x0 > 0) and (x1 - 3*x0 > 0) and (x1 - 4*x0 > 0) and (x1 - 5*x0 > 0) and (x1 - 6*x0 > 0) and (x1 - 7*x0 > 0) and (x1 - 8*x0 > 0) and (x1 - 9*x0 > 0) and (x1 - 10*x0 > 0) and (x1 - 11*x0 > 0) and (x1 - 12*x0 > 0) and (x1 - 13*x0 > 0) and (x1 - 14*x0 > 0) and (x1 - 15*x0 > 0) and (x1 - 16*x0 > 0) and (x1 - 17*x0 > 0) and (x1 - 18*x0 > 0) and (x1 - 19*x0 > 0) and (x1 - 20*x0 > 0) and (x1 - 21*x0 > 0) and (x1 - 22*x0 > 0) and (x1 - 23*x0 > 0) and (x1 - 24*x0 > 0) and (x1 - 25*x0 > 0) and (x1 - 26*x0 > 0) and (x1 - 27*x0 > 0) and (x1 - 28*x0 > 0) and (x1 - 29*x0 > 0) and (x1 - 30*x0 > 0) and (x1 - 31*x0 > 0) and (x1 - 32*x0 > 0))))$
lisp setq(hext1, time())$
lisp prin2t list("@@T", difference(hext1, hext0))$
write "@@N ", rlatnum hexr$
write "@@R ", hexr$
quit$
