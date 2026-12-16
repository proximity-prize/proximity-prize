import ProximityPrize.SubmissionLower.Aux88Shift
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.R6960PrefixReceipt
namespace Aux88
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open Lower6960.HelperPrefix (timesShape scaled_pair)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps)
open scoped Classical
variable {I:Ideal Ambient} {P Q:Jet} {s t b:Shape}
private theorem mem (act:Active I) (du:dual I) {n:ℕ} (hn:0<n)
    (h:orderOn I P n) : toJet P ∈ I := by
  simp only [orderOn,ite_eq_left du,sup_bot_eq] at h
  obtain ⟨a,ha,hs⟩:=h
  exact (act.prime.mem_or_mem ((Ideal.pow_le_self hn.ne' : I^n≤I) hs)).resolve_left ha

private theorem scale (act:Active I) (du:dual I) {n:ℕ} (h:orderOn I P n) (k:ℕ) :
    orderOn I (P^k) (n*k) := by
  simp only [orderOn,ite_eq_left du,sup_bot_eq] at h ⊢
  obtain ⟨a,ha,hs⟩:=h
  refine ⟨a^k,fun he=>ha (act.prime.mem_of_pow_mem k he),?_⟩
  rw [map_pow,←mul_pow,pow_mul]
  exact Ideal.pow_mem_pow hs k


private theorem pair (act:Active I) (du:dual I) (cop:K1_14_3_2.ProperPair P Q)
    (js:s.J≤s.B) (jt:t.J≤t.B) (cs:RowCaps P s) (ct:RowCaps Q t)
    {a r:ℕ} (pa:0<a) (pr:0<r) (hp:orderOn I P a) (hq:orderOn I Q r) :
    a*r*sectionDegree I 0 ≤ pairCap s t 0 := by
  let : UniqueFactorizationMonoid Ambient := MvPolynomial.uniqueFactorizationMonoid (Fin 4)
  have hc:IsRelPrime (toJet (P^r)) (toJet (Q^a)):=by
    rw [map_pow,map_pow]
    exact (K1_14_2_2R.toJet_relPrime_of_properPair cop).pow_left.pow_right
  have ar:=Nat.mul_pos pa pr
  have le:=P1_7_4_2.sections (P^r) (Q^a) (timesShape r s) (timesShape a t)
    {I} 0 ((a*r)*(a*r)) (pow_ne_zero _ cop.left_ne) (pow_ne_zero _ cop.right_ne)
    hc (Nat.mul_le_mul_left r js) (Nat.mul_le_mul_left a jt)
    (Lower6960.PrefixRows.power_caps cop.left_ne cs r)
    (Lower6960.PrefixRows.power_caps cop.right_ne ct a) (Nat.mul_pos ar ar) (by
      intro J hj
      obtain rfl:=Finset.mem_singleton.mp hj
      have hh:=K1_14_2_2_4_4.proof _ _ _ act (a*r) ar (scale act du hp r)
        (by rw [mul_comm];exact scale act du hq a)
      rw [ite_eq_left du,pow_two] at hh
      exact ⟨act,fun _=>hh⟩)
  have sc:pairCap (timesShape r s) (timesShape a t) 0=a*r*pairCap s t 0:=by
    rw [scaled_pair]
    change r*(s.B*(a*t.J)+a*t.B*s.J-s.J*(a*t.J))=a*r*(s.B*t.J+t.B*s.J-s.J*t.J)
    simp only [Nat.mul_sub,Nat.mul_add]
    congr 1 <;> ring
  rw [sc,mul_assoc (a*r)] at le
  apply Nat.le_of_mul_le_mul_left _ ar
  simpa only [mass,Finset.sum_singleton] using le



open K1_14_2_2_4_3 (ordinaryIncl ordinary_contraction)
private theorem graph {f:Jet} (act:Active I) (du:dual I) (comp:chainCompatible P P I)
    (ir:Irreducible f) (dvd:f∣P) (z:f.natDegree=0) (sm:(ownShape f).B<K1.p)
    {a:ℕ} (pa:0<a) (h:orderOn I f a) : a*sectionDegree I 0 ≤ (ownShape f).B := by
  let e:=f.coeff 0
  have eq:(C e:Jet)=f:=(eq_C_of_natDegree_eq_zero z).symm
  have ei:Irreducible e:=by
    have hc:Irreducible (C e:Jet):=eq.symm ▸ ir
    refine ⟨fun hh=>hc.not_isUnit (hh.map C),?_⟩
    intro x y he
    exact (hc.isUnit_or_isUnit (show C e=C x*C y by rw [he,map_mul])).imp isUnit_C.mp isUnit_C.mp
  have he:ordinaryIncl e ∈ I := by rw [K1_14_2_2_4_3.ordinaryIncl_apply,eq];exact mem act du pa h
  have ep:0<e.natDegree:=by
    have hmem:e∈I.comap ordinaryIncl:=he
    have hn:I.comap ordinaryIncl ≠ ⊥:=fun hz=>ei.ne_zero (by simpa [hz] using hmem)
    obtain ⟨g,_,gp,hg⟩:=ordinary_contraction act hn
    rw [hg,Ideal.mem_span_singleton] at hmem
    exact gp.trans_le (natDegree_le_of_dvd hmem ei.ne_zero)
  have be:(ownShape f).B=e.natDegree:=by
    rw [←eq];exact K1_14_2_2_2_1.jetDegree_C e
  have bd:0<(ownShape f).B:=be.symm ▸ ep
  have jz:(ownShape f).J=0:=z
  obtain ⟨g,u,clr,hpair,_⟩:=K1_14_3R.ordinary_graph e ei ep (be ▸ sm)
  let t:Shape:={ownShape f with J:=1}
  have c1:RowCaps f t:=by
    intro v y hy
    obtain ⟨hb,hj,hu⟩:=own_caps f v y hy
    exact ⟨hb,hj.trans (show (ownShape f).J≤1 by omega),hu⟩
  have ed:C e ∣ P:=eq.symm ▸ dvd
  have hx:=comp e ei ep ed ed he g u clr
  have hx1:orderOn I (K1_14_3R.chainCutter g) 1:=by
    refine ⟨1,act.prime.one_notMem,?_⟩
    rw [one_mul,pow_one];exact Ideal.mem_sup_left hx
  have ct:=K1_14_3R.chainCutter_caps_of_dvd ir.ne_zero c1 (by exact le_rfl) (dvd_of_eq eq) clr
  rw [eq] at hpair
  have done:=pair act du hpair (own_J_le_B ir.ne_zero) (show t.J≤t.B from bd)
    (own_caps f) ct pa (Nat.zero_lt_succ 0) h hx1
  change a*1*sectionDegree I 0 ≤ (ownShape f).B*1+t.B*(ownShape f).J-(ownShape f).J*1 at done
  simpa only [jz,mul_one,mul_zero,add_zero,Nat.sub_zero] using done


private theorem price (s:Shape) (jb:b.J≤b.B) :
    pairCap s b 0=s.B*b.J+(b.B-b.J)*s.J := by
  change s.B*b.J+b.B*s.J-s.J*b.J=_
  rw [Nat.sub_mul,mul_comm s.J b.J,Nat.add_sub_assoc (Nat.mul_le_mul_right _ jb)]

theorem cut (act:Active I) (du:dual I)
    (nz:P≠0) (nzq:Q≠0) (cap:RowCaps P s) (ct:RowCaps Q t)
    (A:FixedPart P s) (clean:¬fixedOn A.equation I) (nom:NoMovingCommon P Q)
    (compat:chainCompatible P P I)
    (m r N:ℕ) (h1:0<m) (h2:m<K1.p) (h3:0<r) (h4:r<K1.p)
    (os:orderOn I P m) (ot:orderOn I Q m)
    (sm:s.B<K1.p) (su:s.U<K1.p) (js:s.J≤s.B) (jt:t.J≤t.B) (jb:b.J≤b.B)
    (fit:pairCap s b 0 ≤ m*r*N) (sf:s.B ≤ m*N) (rN:r≤b.J) (hm:0<s.J)
    (haux: ∀ f:Jet, Irreducible f → f∣P → UsesSeed f → 0<f.natDegree →
      m*N < pairCap (ownShape f) t 0 → ∃ U:Jet, ¬f∣U ∧ RowCaps U b ∧ orderOn I U r) :
    sectionDegree I 0 ≤ N := by
  by_contra! h
  let _ := act.prime
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
  let unit:=r*N
  let size (f:Jet):=pairCap (ownShape f) b 0
  have one (f:Jet) (ir:Irreducible f) (dvd:f∣P) (a:ℕ) (pa:0<a)
      (hf:orderOn I f a) : unit*a < size f:=by

    have tgt:unit*a < a*r*sectionDegree I 0:=by
      unfold unit;rw [mul_comm (r*N) a,←mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos pa h3)
    refine tgt.trans_le ?_
    have onf := mem act du pa hf
    by_cases hz:f.natDegree=0
    · have sm':(ownShape f).B<K1.p:=
        ((caps_iff _ _).mp (divisor_caps nz cap dvd) 0).trans_lt sm
      have gx:=graph act du compat ir dvd hz sm' pa hf
      unfold size
      rw [price _ jb,mul_right_comm]
      exact (Nat.mul_le_mul gx rN).trans (Nat.le_add_right _ _)
    have clean':f∉Set.range K1_14_3.fixedEmbedding:=by
      rintro ⟨g,hg⟩
      rw [A.factorization] at dvd
      rcases ir.prime.dvd_or_dvd dvd with dl | dr
      · exact clean (I.mem_of_dvd (map_dvd toJet dl) onf)
      · rw [←hg] at ir dr
        exact A.stripped g ir dr
    have uses:UsesSeed f:=by
      by_contra no
      exact clean' (K1_14_3R.fixed_of_no_seed f no)
    have hp:=Nat.pos_of_ne_zero hz
    have cut1:=irreducible_cut ir (fun d=>clean' (nom f ir dvd d hp))
    have fix:=pair act du cut1 (own_J_le_B ir.ne_zero) jt (own_caps f) ct pa h1 hf ot
    have eq1:m*N<pairCap (ownShape f) t 0:=
      (Nat.mul_lt_mul_of_pos_left h h1).trans_le
        ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left m pa)).trans fix)
    obtain ⟨U,nu,cu,hu⟩:=haux f ir dvd uses hp eq1
    exact pair act du (irreducible_cut ir nu) (own_J_le_B ir.ne_zero) jb (own_caps f) cu pa h3 hf hu

  have all (D:Jet) (dvd:D∣P) (n:ℕ) (le:n ≤ m) (test:orderOn I D n)
      (pos:0<n) : unit*n < size D:=by
    induction D using UniqueFactorizationMonoid.induction_on_prime generalizing n with
    | h₁ => exact False.elim (nz (zero_dvd_iff.mp dvd))
    | h₂ v hu =>
      exact False.elim (act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem act du pos test) (hu.map toJet)))
    | h₃ D f nd pf ih =>
      have fd:f∣P:=(dvd_mul_right _ _).trans dvd
      have qd:D∣P:=(dvd_mul_left _ _).trans dvd
      obtain ⟨a,b',eq,hf,hq⟩:=distribute act du f D n (le.trans_lt h2) test
      have ha:0<a → unit*a < size f:=fun h => one f pf.irreducible fd a h hf
      have hb:0<b' → unit*b' < size D:=fun h => ih qd b' (by omega) hq h
      have add:size (f*D)=size f+size D:=by
        unfold size
        simp only [price _ jb,ownShape,factorDegree_add pf.ne_zero nd]
        ring
      rw [add,←eq,mul_add]
      by_cases hz:a=0
      · rw [hz,mul_zero,zero_add]
        exact (hb (by omega)).trans_le (Nat.le_add_left _ _)
      by_cases hw:b'=0
      · rw [hw,mul_zero,add_zero]
        exact (ha (by omega)).trans_le (Nat.le_add_right _ _)
      exact Nat.add_lt_add (ha (by omega)) (hb (by omega))
  have hd:=all P (dvd_refl P) m le_rfl os h1
  have smp:size P ≤ pairCap s b 0:=by
    unfold size
    rw [price _ jb,price _ jb]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ((caps_iff _ _).mp cap 0))
      (Nat.mul_le_mul_left _ ((caps_iff _ _).mp cap 1))
  have contra:=hd.trans_le (smp.trans fit)
  unfold unit at contra
  rw [mul_comm (r*N) m,←mul_assoc] at contra
  exact lt_irrefl _ contra

end
end Aux88
