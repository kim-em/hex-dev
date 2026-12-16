(* Read one formula per line on stdin in the prefix token format of
   scripts/oracle/virtual_subst_isabelle.py, run the exported procedure named
   by the first token (VSGeneral or VSLEG), and print the result in the same
   format, prefixed by "QF" when it is quantifier-free and "Q" otherwise. Each
   answer line starts with "ANS ", which separates it from the compiler's
   warnings on the same stream. *)

fun int s = case IntInf.fromString s of SOME k => k | NONE => raise Fail ("int " ^ s);

fun poly (n :: ts) =
      let
        fun factors 0 acc ts = (acc, ts)
          | factors k acc (v :: e :: ts) =
              factors (k - 1) (VS.hex_mul acc (VS.hex_pow (VS.hex_var (int v)) (int e))) ts
          | factors _ _ _ = raise Fail "factor"
        fun terms 0 acc ts = (acc, ts)
          | terms k acc (c :: f :: ts) =
              let val (t, ts) = factors (IntInf.toInt (int f)) (VS.hex_const (int c)) ts
              in terms (k - 1) (VS.hex_add acc t) ts end
          | terms _ _ _ = raise Fail "term"
      in terms (IntInf.toInt (int n)) (VS.hex_const 0) ts end
  | poly [] = raise Fail "poly";

fun fm ("T" :: ts) = (VS.TrueF, ts)
  | fm ("F" :: ts) = (VS.FalseF, ts)
  | fm ("N" :: ts) = let val (a, ts) = fm ts in (VS.Neg a, ts) end
  | fm ("&" :: ts) = let val (a, ts) = fm ts; val (b, ts) = fm ts in (VS.And (a, b), ts) end
  | fm ("|" :: ts) = let val (a, ts) = fm ts; val (b, ts) = fm ts in (VS.Or (a, b), ts) end
  | fm ("E" :: ts) = let val (a, ts) = fm ts in (VS.ExQ a, ts) end
  | fm ("U" :: ts) = let val (a, ts) = fm ts in (VS.AllQ a, ts) end
  | fm ("L" :: ts) = let val (p, ts) = poly ts in (VS.Atom (VS.Less p), ts) end
  | fm ("Q" :: ts) = let val (p, ts) = poly ts in (VS.Atom (VS.Eq p), ts) end
  | fm ("K" :: ts) = let val (p, ts) = poly ts in (VS.Atom (VS.Leq p), ts) end
  | fm ("Z" :: ts) = let val (p, ts) = poly ts in (VS.Atom (VS.Neq p), ts) end
  | fm (t :: _) = raise Fail ("token " ^ t)
  | fm [] = raise Fail "end of input";

fun showInt k = if k < 0 then "-" ^ IntInf.toString (~ k) else IntInf.toString k;

fun showPoly p =
  let
    val ts = VS.hex_terms p
    fun term (fs, (a, b)) =
      showInt a ^ "/" ^ showInt b ^ " " ^ Int.toString (length fs) ^
        String.concat (map (fn (v, e) => " " ^ showInt v ^ " " ^ showInt e) fs)
  in String.concatWith " " (Int.toString (length ts) :: map term ts) end;

fun show VS.TrueF = "T"
  | show VS.FalseF = "F"
  | show (VS.Neg a) = "N " ^ show a
  | show (VS.And (a, b)) = "& " ^ show a ^ " " ^ show b
  | show (VS.Or (a, b)) = "| " ^ show a ^ " " ^ show b
  | show (VS.ExQ a) = "E " ^ show a
  | show (VS.AllQ a) = "U " ^ show a
  | show (VS.Atom (VS.Less p)) = "L " ^ showPoly p
  | show (VS.Atom (VS.Eq p)) = "Q " ^ showPoly p
  | show (VS.Atom (VS.Leq p)) = "K " ^ showPoly p
  | show (VS.Atom (VS.Neq p)) = "Z " ^ showPoly p
  | show _ = "?";

fun run () =
  case TextIO.inputLine TextIO.stdIn of
    NONE => ()
  | SOME line =>
      let
        val toks = String.tokens Char.isSpace line
        val out =
          (case toks of
             proc :: rest =>
               let
                 val (phi, _) = fm rest
                 val f = if proc = "VSLEG" then VS.vsleg else VS.vSGeneral
                 val psi = f phi
               in (if VS.is_quantifier_free psi then "QF " else "Q ") ^ show psi end
           | [] => "ERR empty")
          handle Fail m => "ERR " ^ m
      in
        TextIO.output (TextIO.stdOut, "ANS " ^ out ^ "\n");
        TextIO.flushOut TextIO.stdOut;
        run ()
      end;

val () = run ();
