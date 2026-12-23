off nat$ load_package redlog$ rlset ofsf$
lisp setq(hext0, time())$
hexr := rlqe(ex(x0, ex(x1, ex(x2, ex(x3, ex(x4, ex(x5, ex(x6, ex(x7, ex(x8, ex(x9, ex(x10, ex(x11, ex(x12, ex(x13, ex(x14, ex(x15, ((x0^2 - 1 < 0) and (x1^2 - 2 < 0) and (x2^2 - 3 < 0) and (x3^2 - 4 < 0) and (x4^2 - 5 < 0) and (x5^2 - 6 < 0) and (x6^2 - 7 < 0) and (x7^2 - 8 < 0) and (x8^2 - 9 < 0) and (x9^2 - 10 < 0) and (x10^2 - 11 < 0) and (x11^2 - 12 < 0) and (x12^2 - 13 < 0) and (x13^2 - 14 < 0) and (x14^2 - 15 < 0) and (x15^2 - 16 < 0)))))))))))))))))))$
lisp setq(hext1, time())$
lisp prin2t list("@@T", difference(hext1, hext0))$
write "@@N ", rlatnum hexr$
write "@@R ", hexr$
quit$
