off nat$ load_package redlog$ rlset ofsf$
lisp setq(hext0, time())$
hexr := rlqe(ex(x1, ((((1)*x0^2 + (1)*x0*x1^2 + (1)*x0*x1 + (1)*x1^2 + (3)*x1 + (-1)*1) > 0) and (((1)*x0^2 + (1)*x0*x1^2 + (1)*x0*x1 + (2)*x1^2 + (5)*x1 + (-2)*1) >= 0) and (((1)*x0^2 + (1)*x0*x1^2 + (1)*x0*x1 + (3)*x1^2 + (7)*x1 + (-3)*1) < 0) and (((1)*x0^2 + (1)*x0*x1^2 + (1)*x0*x1 + (4)*x1^2 + (9)*x1 + (-4)*1) <= 0))))$
lisp setq(hext1, time())$
lisp prin2t list("@@T", difference(hext1, hext0))$
write "@@N ", rlatnum hexr$
write "@@R ", hexr$
quit$
