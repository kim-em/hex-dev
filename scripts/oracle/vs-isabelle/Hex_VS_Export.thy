theory Hex_VS_Export
  imports Virtual_Substitution.Exports Virtual_Substitution.PrettyPrinting
begin

text \<open>Exact integer constructors and an exact term-list reader for the exported
virtual-substitution procedures, so the driver never goes through a printed
polynomial.\<close>

definition hex_const :: "integer \<Rightarrow> real mpoly" where
  "hex_const c = Const (of_int (int_of_integer c))"

definition hex_var :: "integer \<Rightarrow> real mpoly" where
  "hex_var n = Var (nat_of_integer n)"

definition hex_add :: "real mpoly \<Rightarrow> real mpoly \<Rightarrow> real mpoly" where
  "hex_add p q = p + q"

definition hex_mul :: "real mpoly \<Rightarrow> real mpoly \<Rightarrow> real mpoly" where
  "hex_mul p q = p * q"

definition hex_pow :: "real mpoly \<Rightarrow> integer \<Rightarrow> real mpoly" where
  "hex_pow p n = p ^ nat_of_integer n"

definition hex_terms ::
    "real mpoly \<Rightarrow> ((integer \<times> integer) list \<times> (integer \<times> integer)) list" where
  "hex_terms p = map (\<lambda>m.
      (map (\<lambda>(k, v). (integer_of_nat k, integer_of_nat v)) (Poly_Mapping.items m),
       (case quotient_of (rat_of_real (MPoly_Type.coeff p m)) of
          (a, b) \<Rightarrow> (integer_of_int a, integer_of_int b))))
    (monomials_list p)"

export_code hex_const hex_var hex_add hex_mul hex_pow hex_terms
  VSGeneral VSLEG is_quantifier_free
  TrueF FalseF Atom And Or Neg ExQ AllQ ExN AllN Less Eq Leq Neq
  in SML module_name VS file_prefix vs

end
