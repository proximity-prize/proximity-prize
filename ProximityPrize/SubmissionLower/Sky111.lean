-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky110

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzTinyPack -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
variable {u v c b : FieldL}
theorem law_monomial {T : Type} [CommRing T] (f : XField →+* T) (d : Exp) (a : XField)
    (u v x z : T) : eval₂Hom f ![u,v,x,z] (monomial d a) =
    f a * (u^d 0*v^d 1*x^d 2*z^d 3) := by
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
  rfl
theorem pack_row {T : Type} [CommRing T] (f : XField →+* T) (d : Exp) (a : XField)
    (u v x z : T) : eval₂Hom f ![u,v,x,z] (monomial (packExp d) a) =
    eval₂Hom f ![u,v,z,z^p] (monomial d a) := by
  rw [law_monomial,law_monomial,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one,
    tag,pow_add,pow_mul,mul_assoc (u ^ d 0 * v ^ d 1)]
theorem law_pack (H : Law) (u v : FieldL) :
    lawAt u v (pack H) = seedAt u v H := by
  rw [pack,reindex,map_sum]
  conv_rhs => rw [H.as_sum,map_sum]
  exact sum_congr rfl fun d _ => pack_row scalar d (H.coeff d) u v (symbol 2) (symbol 3)
theorem law_fixed (v : FieldL) (hv : degreeOf 1 H = 0) :
    lawAt (symbol 0) v H = readLaw H := by
  apply MvPolynomial.hom_congr_vars (f₁:=lawAt (symbol 0) v)
    (f₂:=readLaw) (p₁:=H) _ _ rfl
  · ext c : 1
    exact lawAt_C _ _ c
  intro j hj _
  have h : j ≠ 1 := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hv
  rw [lawAt_X]
  fin_cases j <;> first | rfl | contradiction
theorem seed_ne (v : FieldL) (hn : H ≠ 0) (hv : degreeOf 1 H = 0)
    (ha : degreeOf 2 H < p) : seedAt (symbol 0) v H ≠ 0 := by
  rw [← law_pack,law_fixed _ (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le))]
  exact readLaw_ne (pack_ne ha hn)
theorem along_aux {T : Type} [Field T] (f : XField →+* T) (a c b x z : T)
    (hh : ∀ u, eval₂Hom f ![u,c*u+b,x,z] H = 0) :
    OnLine H (eval₂Hom f ![a,c*a+b,x,z]) := by
  let ρ : Law →+* T := eval₂Hom f ![a,c*a+b,x,z]
  have hm : ρ.comp MvPolynomial.C = f := by
    ext t : 1
    exact eval₂Hom_C ..
  refine ⟨c,b,?_,?_⟩
  · rw [eval₂Hom_X',eval₂Hom_X'];rfl
  intro u
  rw [hm,eval₂Hom_X',eval₂Hom_X']
  exact hh u
theorem along (hh : ∀ u, seedAt u (c*u+b) H = 0) :
    OnLine H (seedAt (symbol 0) (c*symbol 0+b)) :=
  along_aux scalar (symbol 0) c b (symbol 3) (symbol 3 ^ p) hh
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyObstruct -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
variable {u v c b : FieldL}
theorem eliminated (hi : Irreducible H) (hv : degreeOf 1 H = y) (hy : 0 < y)
    (ha : degreeOf 2 H ≤ a) (hR : ¬H ∣ G) (hvR : degreeOf 1 G ≤ w)
    (haR : degreeOf 2 G ≤ n) :
    ∃ D : Law, D ≠ 0 ∧ degreeOf 1 D = 0 ∧ degreeOf 2 D ≤ y*n+w*a ∧
      ∀ ρ : Law →+* FieldL, ρ H = 0 → ρ G = 0 → ρ D = 0 :=
  ⟨(LawRow.Syl.mat H G w y).det,LawRow.Syl.det_ne hi hv hy hvR hR,
    LawRow.Syl.degree_V ..,LawRow.Syl.degree_Z ha haR,
    fun ρ => LawRow.Syl.det_zero ρ hy hv.le hvR⟩
theorem obstruction (line : LineLaw) (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 3) (ha : degreeOf 2 H ≤ 11000)
    (hh : ∀ u, seedAt u (c*u+b) H = 0) : False := by
  obtain ⟨R,hR,hvR,haR,hG⟩ := line hi hx hv ha
  obtain ⟨D,hn,hd,he,hf⟩ := eliminated hi hv (by decide) ha hR hvR haR
  let ρ := seedAt (symbol 0) (c*symbol 0+b)
  exact seed_ne _ hn hd (he.trans_lt (by decide)) (hf ρ
    (hh (symbol 0)) (hG ρ (along hh)))
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyRoot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem piece_linear {i : Fin 4} (hi : degreeOf i P ≤ 1) :
    P = (parts i P).coeff 0 + (parts i P).coeff 1 * MvPolynomial.X i := by
  have hh : (parts i P).natDegree < 2 := Nat.lt_succ_of_le ((parts_degree i P).trans hi)
  conv_lhs => rw [← parts_at i P,Polynomial.eval_eq_sum_range' hh]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
theorem coeff_free {i : Fin 4} (hi : i = 0 ∨ i = 1) (hp : jdeg P ≤ 1) :
    jdeg ((parts i P).coeff 1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply jdeg_le.mpr
  intro t ht
  obtain ⟨e,he,hv,rfl⟩ := parts_support ht
  have hh := (jdeg_index he).trans hp
  rcases hi with rfl|rfl <;> simp <;> omega
theorem constant_low (hp : jdeg P ≤ 1) : jdeg ((parts 1 P).coeff 0) ≤ 1 := by
  apply jdeg_le.mpr
  intro t ht
  obtain ⟨e,he,hv,rfl⟩ := parts_support ht
  have hh := (jdeg_index he).trans hp
  simp
  omega
theorem line_root (hp : jdeg P ≤ 1) (hv : degreeOf 1 P = 1) :
    ∃ c b : FieldL, ∀ u, panelAt u (c*u+b) P = 0 := by
  let R := (parts 1 P).coeff 0
  let V := (parts 1 P).coeff 1
  let U := (parts 0 R).coeff 1
  let T₀ := (parts 0 R).coeff 0
  have hR : jdeg R ≤ 1 := constant_low hp
  have hV : jdeg V = 0 := coeff_free (Or.inr rfl) hp
  have hU : jdeg U = 0 := coeff_free (Or.inl rfl) hR
  have hZ : jdeg T₀ = 0 := by
    have h₀ := parts_clean 0 R 0
    have h₁ := (parts_other R 0 1 0).trans (parts_clean 1 P 0).le
    apply Nat.eq_zero_of_le_zero
    apply jdeg_le.mpr
    intro e he
    exact Nat.add_le_add (degreeOf_le_iff.mp h₀.le e he) (degreeOf_le_iff.mp h₁ e he)
  have hne : P ≠ 0 := by rintro rfl; simp at hv
  have hnv : read V ≠ 0 := read_ne (show V ≠ 0 by unfold V;rw [← hv];exact part_exists _ hne)
  have hs : P = R + V * vVar := piece_linear hv.le
  have hr : R = T₀ + U * uVar := piece_linear ((degree0 R).trans hR)
  refine ⟨-read U / read V,-read T₀ / read V,?_⟩
  intro u
  rw [hs,hr,map_add,map_mul,map_add,map_mul,panelAt_u,panelAt_v,
    panelAt_fixed _ _ hZ,panelAt_fixed _ _ hU,panelAt_fixed _ _ hV]
  field_simp
  ring
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyProduct -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
open Switch
theorem rev_rev (J : Switch) : J.rev.rev = J := by
  cases J
  simp [Switch.rev]
theorem product (hj : J.Base) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hb : jdeg (P*Q)+degreeOf 1 (P*Q) ≤ n) :
    J.map2.lift (jdeg P+degreeOf 1 P) P ∣ J.map2.lift n (P*Q) := by
  have ha : J.map2.Respects inc J.rev.back := by simpa only [rev_rev] using rev_spec hj.revBase
  let i := jdeg P+degreeOf 1 P
  have h : i + (jdeg Q+degreeOf 1 Q) ≤ n := by
    rw [show jdeg (P*Q) = jdeg P+jdeg Q from weightedTotalDegree_mul _ _ _ hp hq,
      degreeOf_mul_eq hp hq] at hb
    unfold i
    omega
  have hQ : jdeg Q+degreeOf 1 Q ≤ n-i := by omega
  refine ⟨J.map2.lift (n-i) Q, ?_⟩
  apply IsFractionRing.injective Panel FieldP
  change inc _ = inc _
  rw [ha.read hb,map_mul,map_mul,ha.read le_rfl,ha.read hQ,
    show inc J.map2.D^n = inc J.map2.D^i * inc J.map2.D^(n-i)
      by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  unfold i
  ring
def legal (P : Panel) : Prop :=
  ∀ C : Panel, C ∣ P → jdeg C ≤ 1 → degreeOf 1 C = 1 → False
theorem raw_vanish {b : XField} (hb : b ≠ 0)
    (he : embed P = MvPolynomial.C b * pack H)
    (hj : J.Base) {u v : FieldL}
    (hs : panelAt u v (J.F^n * (J.B^n*P)) = 0) : seedAt u v H = 0 := by
  rw [map_mul,map_mul,map_pow,map_pow,panelAt_fixed _ _ hj.f,panelAt_fixed _ _ hj.b] at hs
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
    (pow_ne_zero _ (read_ne hj.fn)))).resolve_left (pow_ne_zero _ (read_ne hj.bn))
  rw [panelAt,RingHom.comp_apply,he,map_mul,law_pack,lawAt_C] at hh
  exact (mul_eq_zero.mp hh).resolve_left (readLaw_ne (C_ne_zero.mpr hb))
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyExclude -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem no_line (line : LineLaw) (hi : Irreducible H)
    (hx : jetDegree H = 5) (hv : degreeOf 1 H = 3) (ha : degreeOf 2 H ≤ 11000)
    {b : XField} (hb : b ≠ 0) (he : embed P = MvPolynomial.C b * pack H)
    (hj : J.Base) (hn : P ≠ 0) (hk : jdeg P + degreeOf 1 P ≤ n) :
    legal (J.map2.lift n P) := by
  intro Q hq hu hv'
  let U := J.rev.map2.lift (jdeg Q+degreeOf 1 Q) Q
  have hd := hj.lift_ne hn hk
  obtain ⟨W,hW⟩ := hq
  have hq' : Q*W ≠ 0 := hW ▸ hd
  have hm := hj.base_linear
  have hc : jdeg (Q*W)+degreeOf 1 (Q*W) ≤ n := by
    rw [← hW]
    exact (Nat.add_le_add (hm.jet _ _) (hm.slope _ _)).trans hk
  have h₁ : U ∣ J.F^n * (J.B^n*P) := by
    rw [← recover hj hk,hW]
    exact product hj.revBase (left_ne_zero_of_mul hq') (right_ne_zero_of_mul hq') hc
  have h₂ : degreeOf 1 U = 1 :=
    (exact_slope hj.revBase (left_ne_zero_of_mul hq') le_rfl).trans hv'
  obtain ⟨c,t,hct⟩ := line_root ((hj.revBase.base_linear.jet _ _).trans hu) h₂
  apply obstruction (c := c) (b := t) line hi hx hv ha
  intro u
  apply raw_vanish hb he hj (n := n)
  have hm := map_dvd (panelAt u (c*u+t)) h₁
  rwa [hct u,zero_dvd_iff] at hm
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyExact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {a b l r x z h k c e n lo hi : ℕ}
namespace Line
variable {H G : Law} {J : Switch} {n : ℕ}
theorem tag_unique (hm : degreeOf 2 H < p) :
    Set.InjOn packExp (H.support : Set Exp4) := by
  intro u hu v hv he
  have hs (j : Fin 4) := DFunLike.congr_fun he j
  have h₀ := hs 0
  have h₁ := hs 1
  have h₃ := hs 3
  simp only [packExp0,packExp1,packExp3] at h₀ h₁ h₃
  exact tag_inj (i := v 0) (j := v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
    (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem exact_pack (hm : degreeOf 2 H < p) : degreeOf 1 (pack H) = degreeOf 1 H := by
  apply le_antisymm (pack_degree1 H)
  apply degreeOf_le_iff.mpr
  intro u hu
  have hc := reindex_coeff (H := H) (tag_unique hm) hu
  have he : packExp u ∈ (pack H).support :=
    mem_support_iff.mpr (hc.trans_ne (mem_support_iff.mp hu))
  simpa only [packExp1] using monomial_le_degreeOf 1 he
theorem lifted_slope {b : XField} (hb : b ≠ 0) (he : embed P = MvPolynomial.C b * pack H)
    (hm : degreeOf 2 H < p) (hn : H ≠ 0) (hs : degreeOf 1 P ≤ degreeOf 1 (pack H)) :
    degreeOf 1 P = degreeOf 1 H := by
  have hv := embed_deg P 1
  rw [he,degreeOf_mul_eq (C_ne_zero.mpr hb) (pack_ne hm hn),degreeOf_C,zero_add] at hv
  exact (le_antisymm hs hv).trans (exact_pack hm)
end Line
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyLight -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem entries_five_low (hn : H ≠ 0) (hm : degreeOf 3 H = 0) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hv d hd)
  have hh := slice_low_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem low_quadratic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1)
    (hm : degreeOf 3 H = 0) (hx : jetDegree H ≤ 2)
    (hc : Counts g Γ H) : Γ.card ≤ 3936 * seedDegree H + 23 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Allowed f l (anchor i) (symbol r i) (seedDegree H) := by
    exact allowed_of_value5 (f := f) (a := l) (entries_five_low hn hm le_rfl hx hv)
      (fun z => entries_apply le_rfl hx hv (hc z z.property)) _ _
  unfold Allowed at ht
  choose A hx hy hw using ht
  exact h.station_count hΓ A hx hy fun z hz i => hw i ⟨z,hz⟩
def Light (f : K → Polynomial L) (Γ : Finset K) : Prop :=
  ∀ {Δ : Finset K}, Δ ⊆ Γ → ∀ {P : Panel}, P ≠ 0 → degreeOf 1 P ≤ 1 → jdeg P ≤ 2 →
    Solves f Δ P → Δ.card ≤ 3936*(degreeOf 3 P+2)+23
theorem light (ht : Transfer J f g t) (h : Input r g t B V F a w) :
    Light (raw f) t := by
  intro Δ hs P hn hv hu hf
  let Q := J.map2.lift (jdeg P+degreeOf 1 P) P
  have hc := ht.toBase.base_linear
  have hd : degreeOf 3 Q ≤ degreeOf 3 P+2 :=
    (ht.toBase.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      (Nat.add_le_add_left hu _)
  have hq : Q ≠ 0 := ht.toBase.lift_ne hn le_rfl
  have he := low_quadratic h hs (place_ne hq)
    ((place_deg₁ _).trans ((hc.slope _ _).trans hv)) (place_deg₃ _)
    ((place_jdeg _).trans ((hc.jet _ _).trans hu)) (place_count (ht.back hs hf))
  exact he.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((place_seed _).trans hd)) _)
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
structure FieldData (A : I → Frame) (f : K → Polynomial L) (Γ : Finset K) : Prop where
  grid : GridData A f Γ
  low : Light f Γ
  weak : ∀ E, 42614129160 ≤ E → WeakPrices f Γ E
theorem FieldData.mono (h : FieldData A f Γ) (hΔ : Δ ⊆ Γ) : FieldData A f Δ :=
  ⟨h.grid.mono hΔ,fun {_} hs => h.low (hs.trans hΔ),
    fun E hE {_} hs => h.weak E hE (hs.trans hΔ)⟩
def weight (P : Panel) := degreeOf 3 P + 5000000*degreeOf 1 P
theorem weight_mul (hp : P ≠ 0) (hq : Q ≠ 0) : weight (P*Q) = weight P+weight Q := by
  rw [weight,weight,weight,degreeOf_mul_eq hp hq,degreeOf_mul_eq hp hq]
  omega
theorem find_slope (hv : 0 < degreeOf 1 P) :
    ∃ Q : Panel, Q ∣ P ∧ Irreducible Q ∧ 0 < degreeOf 1 Q := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hv
  | unit u hu =>
    have he := deg_dvd 1 (hu.dvd : u ∣ (1 : Panel)) one_ne_zero
    simp at he
    omega
  | mul Q J hQ hJ ih =>
    rw [degreeOf_mul_eq hJ.ne_zero hQ] at hv
    by_cases he : 0 < degreeOf 1 J
    · exact ⟨J,dvd_mul_right ..,hJ,he⟩
    obtain ⟨R,hR,hi,hr⟩ := ih (by omega)
    exact ⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
theorem split_solves (hs : Solves f Γ (P*Q)) :
    ∃ Δ ⊆ Γ, ∃ Ω ⊆ Γ, Solves f Δ P ∧ Solves f Ω Q ∧ Δ.card+Ω.card=Γ.card := by
  let Δ := Γ.filter fun z => sample (f z) (label z) P = 0
  let Ω := Γ.filter fun z => ¬sample (f z) (label z) P = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  refine ⟨Δ,hΔ,Ω,hΩ,fun _ hz => (mem_filter.mp hz).2,?_,card_filter_add_card_filter_not _⟩
  intro z hz
  have he := hs z (hΩ hz)
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (mem_filter.mp hz).2
theorem scalar (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hu : jdeg P ≤ 5) (hv : degreeOf 1 P = 0) (hz : 14450 ≤ z) :
    Γ.card ≤ z*weight P+1024 := by
  have hc := hg.grid.values (Subset.refl _) hn hv ((degree0 P).trans hu) le_rfl
    (by decide) (by decide) hf
  have hh := Nat.mul_le_mul_right (weight P) hz
  unfold weight at *
  omega
theorem strong (hg : FieldData A f Γ) (hi : Irreducible P) (hf : Solves f Γ P)
    (hs : Small (jdeg P) (degreeOf 1 P)) (hz : 14450 ≤ z)
    (hh : 2 < degreeOf 1 P → 385000 ≤ z) :
    Γ.card ≤ z*weight P := by
  have hp : 2 ≤ degreeOf 1 P ∧ jdeg P ≤ 5 := by unfold Small at hs;omega
  have hc : charge (degreeOf 1 P) ≤ z := by unfold charge;split <;> omega
  refine (piece hg.grid hi hs ?_ ?_ hf).trans (Nat.mul_le_mul_right _ hc)
  · unfold weight;omega
  unfold weight;omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyNear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
theorem near_prime (hg : FieldData A f Γ) (hi : Irreducible P) (hf : Solves f Γ P)
    (hp : 0 < degreeOf 1 P) (hv : degreeOf 1 P ≤ 4)
    (hu : jdeg P ≤ degreeOf 1 P+1) (hz : 14450 ≤ z)
    (hh : 2 < degreeOf 1 P → 385000 ≤ z) :
    Γ.card ≤ z*weight P := by
  by_cases h₁ : degreeOf 1 P = 1
  · have hc := hg.low (Subset.refl _) hi.ne_zero h₁.le (by omega) hf
    refine le_trans ?_ (Nat.mul_le_mul_right (weight P) hz)
    unfold weight;omega
  have hm := degree1 P
  exact strong hg hi hf (by unfold Small; omega) hz hh
theorem near_count (n : ℕ) (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (he : degreeOf 1 P = n) (hv : n ≤ 4) (hu : jdeg P ≤ n+1) (hz : 14450 ≤ z)
    (hh : 2 < n → 385000 ≤ z) : Γ.card ≤ z*weight P+1024 := by
  induction n using Nat.strong_induction_on generalizing Γ P with
  | ind n ih =>
    by_cases hp : 0 < degreeOf 1 P
    · obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope hp
      have hR := right_ne_zero_of_mul hn
      have hm := degree1 Q
      have hk := degree1 R
      rw [degreeOf_mul_eq hi.ne_zero hR] at he
      rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
      obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
      have hc := near_prime (hg.mono hΔ) hi h₁ hQ (by omega) (by omega) hz (by omega)
      have hd := ih (degreeOf 1 R) (by omega) (hg.mono hΩ) hR h₂ rfl (by omega)
        (by omega) (by omega)
      rw [weight_mul hi.ne_zero hR,mul_add]
      omega
    exact scalar hg hn hf (by omega) (by omega) hz
theorem near_pair (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P ≤ 2) (hu : jdeg P ≤ 3) :
    Γ.card ≤ 14450*weight P+411250000000000 := by
  by_cases hp : degreeOf 1 P ≤ 1
  · let E := max 42614129160 (degreeOf 3 P + 3)
    have ht : 42614129160 ≤ E := le_max_left ..
    have hc := hg.grid.full ht (hg.weak E ht) hn hp hu (le_max_right ..) hf
    unfold E at hc
    unfold weight;omega
  exact (near_count _ hg hn hf rfl (by omega) (by omega) le_rfl (by omega)).trans
    (Nat.add_le_add_left (by decide) _)
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyWhole -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {d y B w m u S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
variable {Δ Ω : Finset K} {n z a b h e : ℕ}
def whole (y m : ℕ) := if y = 2 then 14450*m+1024 else
  max (385000*m+1024) (14450*m+411250000001024)
theorem fifth (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = 3) (hu : jdeg P ≤ 5) (hl : Line.legal P) :
    Γ.card ≤ whole 3 (weight P) := by
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show 0 < degreeOf 1 P by omega)
  have hR := right_ne_zero_of_mul hn
  have hm := degree1 Q
  have hk := degree1 R
  rw [degreeOf_mul_eq hi.ne_zero hR] at hv
  rw [show jdeg (Q*R) = jdeg Q+jdeg R from weightedTotalDegree_mul _ _ _ hi.ne_zero hR] at hu
  obtain ⟨Δ,hΔ,Ω,hΩ,h₁,h₂,hΓ⟩ := split_solves hf
  rw [whole,ite_eq_right (by decide),weight_mul hi.ne_zero hR,mul_add,mul_add]
  by_cases hz : degreeOf 1 Q = 3
  · have hc := strong (hg.mono hΔ) hi h₁ (by unfold Small;omega)
      (show 14450 ≤ 385000 by decide) (by omega)
    have hd := scalar (hg.mono hΩ) hR h₂ (by omega) (by omega) (show 14450 ≤ 385000 by decide)
    omega
  have hl₁ : ¬(jdeg Q ≤ 1 ∧ degreeOf 1 Q = 1) := fun he => hl Q (dvd_mul_right ..) he.1 he.2
  have hl₂ : ¬(jdeg R ≤ 1 ∧ degreeOf 1 R = 1) := fun he => hl R (dvd_mul_left ..) he.1 he.2
  by_cases hq₁ : degreeOf 1 Q = 1
  · have hc := near_pair (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega)
    have hd := near_count 2 (hg.mono hΩ) hR h₂ (by omega) (by omega) (by omega) le_rfl (by omega)
    omega
  · have hc := near_count 2 (hg.mono hΔ) hi.ne_zero h₁ (by omega) (by omega) (by omega) le_rfl (by omega)
    have hd := near_pair (hg.mono hΩ) hR h₂ (by omega) (by omega)
    omega
theorem all_count (hg : FieldData A f Γ) (hn : P ≠ 0) (hf : Solves f Γ P)
    (hv : degreeOf 1 P = y) (hu : jdeg P ≤ d) (hs : Small d y)
    (hl : d = 5 → y = 3 → Line.legal P) :
    Γ.card ≤ whole y (weight P) := by
  unfold Small at hs
  by_cases hy : y = 2
  · rw [whole,ite_eq_left hy]
    exact near_count y hg hn hf hv (by omega) (by omega) le_rfl (by omega)
  by_cases hx : d = 5 ∧ y = 3
  · rw [hx.2]
    exact fifth hg hn hf (by omega) (by omega) (hl hx.1 hx.2)
  rw [whole,ite_eq_right hy]
  exact le_max_of_le_left (near_count y hg hn hf hv (by omega) (by omega) (by decide) (by omega))
theorem final_count (hy : y ≤ 4) (hb : 1 ≤ b)
    (he : e ≤ 2130706433*b+11010+5000000*y) (hc : n ≤ whole y e) :
    n ≤ (if y = 2 then 14550 else 400000)*(2130706433*b+30100) := by
  unfold whole at hc
  split at hc
  next h => rw [ite_eq_left h];omega
  next h => rw [ite_eq_right h];omega
end Tiny
end Pressure
end Quartz71
end
end

/- QuartzTinyAngular -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Tiny
open Sheet
variable {P Q : Panel} {H : Law} {J : Switch}
variable {r : I → K} {g F f : Decoders} {t Γ Δ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {E z d y n b e : ℕ}
theorem angular (line : LineLaw) (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hs : Small (jetDegree H) (degreeOf 1 H))
    (ha : degreeOf 2 H ≤ 11000) (hc : Counts g Γ H) :
    ∃ Q : Panel, Q ≠ 0 ∧ Solves (raw f) Γ Q ∧ degreeOf 1 Q = degreeOf 1 H ∧
      jdeg Q ≤ jetDegree H ∧ degreeOf 3 Q ≤ seedDegree H+10 ∧
      (jetDegree H = 5 → degreeOf 1 H = 3 → Line.legal Q) := by
  have hm : degreeOf 2 H < p := ha.trans_lt (by decide)
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hi.ne_zero) h₀.symm
  have hv := Line.lifted_slope hb h₀ hm hi.ne_zero h₂
  have hu := h₁.trans (pack_jdeg H)
  have hx : jdeg P+degreeOf 1 P ≤ 10 := by unfold Small at hs; omega
  have hr := ht.toBase.revBase
  let Q := J.rev.map2.lift 10 P
  have he : degreeOf 3 Q ≤ degreeOf 3 P+10 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,hr.lift_ne hp hx,?_,(exact_slope hr hp hx).trans hv,
    (hr.base_linear.jet _ _).trans hu,
    he.trans (Nat.add_le_add_right (h₃.trans (pack_degree3 H)) _),
    fun hl hv' => Line.no_line line hi hl hv' ha hb h₀ hr hp hx⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  apply (hr.fit_spec hh).zero hx
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem field_data (ho : Output B V F g f w t)
    (h : Input r g t B V F a w) : FieldData (frame r B V F w) (raw f) t := by
  have ht := bank_transfer h ho
  refine ⟨?_,light ht h,fun _ hE => ht.weakPrices h hE⟩
  exact ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz => ho.degree h hz,
    fun _ hz => ho.hits h hz,ht.valuePrices h⟩
theorem direct (line : LineLaw) (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hi : Irreducible H) (hs : Small (jetDegree H) (degreeOf 1 H))
    (ha : degreeOf 2 H ≤ 11000) (hb : 1 ≤ b) (he : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) :
    Γ.card ≤ (if degreeOf 1 H = 2 then 14550 else 400000)*(2130706433*b+30100) := by
  obtain ⟨f,ho⟩ := output_exists h
  obtain ⟨Q,hq,hf,hv,hu,hd,hl⟩ := angular line (bank_transfer h ho) hΓ hi hs ha hc
  have hg := (field_data ho h).mono hΓ
  have hw := all_count hg hq hf hv hu hs hl
  apply final_count _ hb _ hw
  · unfold Small at hs; omega
  unfold seedDegree Soft.Twist.p at hd
  unfold weight
  omega
end Tiny
end Pressure
end Quartz71
end
end

/- IrisLineParts -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {i : Fin 4} {F : Law} {n : ℕ} {d : Fin 4 →₀ ℕ}
def parts (i : Fin 4) : Law →ₐ[XField] Polynomial Law :=
  aeval (fun j => if j = i then Polynomial.X else Polynomial.C (MvPolynomial.X j))
theorem parts_free (hw : degreeOf i F = 0) : parts i F = Polynomial.C F := by
  apply MvPolynomial.hom_congr_vars (f₁:=(parts i).toRingHom)
    (f₂:=(Polynomial.C : Law →+* Polynomial Law)) (p₁:=F) _ _ rfl
  · ext c : 1
    exact (parts i).commutes c
  intro j hj _
  have h : j ≠ i := by rintro rfl;exact mem_vars_iff_degreeOf_ne_zero.mp hj hw
  change parts i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  rw [parts,aeval_X,ite_eq_right h]
theorem parts_at (i : Fin 4) (F : Law) :
    (parts i F).eval (MvPolynomial.X i) = F := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [parts_free (degreeOf_C _ _),Polynomial.eval_C]
  | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,Polynomial.eval_mul,hf,parts,aeval_X]
    split
    · subst j;rw [Polynomial.eval_X]
    rw [Polynomial.eval_C]
theorem parts_mono (i : Fin 4) (d : Fin 4 →₀ ℕ) (c : XField) :
    parts i (monomial d c) =
      Polynomial.C (monomial (d.erase i) c) * Polynomial.X^(d i) := by
  by_cases h : c = 0
  · rw [h,map_zero,map_zero,map_zero,map_zero,zero_mul]
  have he : d = d.erase i + Finsupp.single i (d i) := by
    ext j;by_cases hj : j = i
    · subst j;simp
    simp [Finsupp.erase_ne hj,hj]
  have hw : degreeOf i (monomial (d.erase i) c) = 0 := by
    rw [degreeOf_monomial_eq _ _ h,Finsupp.erase_same]
  conv_lhs => rw [he,monomial_add_single,map_mul,parts_free hw,map_pow,parts,aeval_X,ite_eq_left rfl]
theorem slot_sum {ι : Type} (s : Finset ι) (p : ι → Polynomial Law) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Polynomial.coeff_add,ih]
theorem parts_support (h : d ∈ ((parts i F).coeff n).support) :
    ∃ e ∈ F.support, e i = n ∧ d = e.erase i := by
  by_contra! hc
  apply mem_support_iff.mp h
  conv_lhs => rw [as_sum F,map_sum,slot_sum,coeff_sum]
  refine sum_eq_zero (fun e he => ?_)
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    exact (hc e he h.symm).symm
  rfl
theorem parts_clean (i : Fin 4) (F : Law) (n : ℕ) :
    degreeOf i ((parts i F).coeff n) = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro d hd
  obtain ⟨e,_,_,rfl⟩ := parts_support hd
  exact Finsupp.erase_same.le
theorem parts_degree (i : Fin 4) (F : Law) : (parts i F).natDegree ≤ degreeOf i F := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra hc
  obtain ⟨d,hd⟩ := support_nonempty.mpr hc
  obtain ⟨e,he,rfl,_⟩ := parts_support hd
  exact hn.not_ge (monomial_le_degreeOf i he)
theorem parts_other (F : Law) (i e : Fin 4) (n : ℕ) :
    degreeOf e ((parts i F).coeff n) ≤ degreeOf e F := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨f,hf,_,rfl⟩ := parts_support hd
  by_cases h : e = i
  · rw [h,Finsupp.erase_same]; omega
  rw [Finsupp.erase_ne h]
  exact monomial_le_degreeOf e hf
variable {P : Law} {e : Fin 4 →₀ ℕ}
theorem parts_at_exp (i : Fin 4) (he : e ∈ P.support) :
    ((parts i P).coeff (e i)).coeff (e.erase i) = P.coeff e := by
  conv_lhs => rw [as_sum P,map_sum,slot_sum,coeff_sum]
  rw [sum_eq_single_of_mem e he]
  · rw [parts_mono,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,coeff_monomial,ite_eq_left rfl]
  intro t _ ht
  rw [parts_mono,Polynomial.coeff_C_mul_X_pow]
  split
  next h =>
    rw [coeff_monomial,ite_eq_right]
    intro hh
    apply ht
    ext j
    by_cases hj : j = i
    · subst j;exact h.symm
    simpa only [Finsupp.erase_ne hj] using DFunLike.congr_fun hh j
  rfl
theorem part_exists (i : Fin 4) (hn : P ≠ 0) :
    ((parts i P).coeff (degreeOf i P)) ≠ 0 := by
  obtain ⟨e,he,hw⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hn)
    (fun d => d i)
  rw [degreeOf_eq_sup,hw]
  intro h
  apply mem_support_iff.mp he
  rw [← parts_at_exp i he,h]
  rfl
theorem parts_degree_exact (i : Fin 4) (hn : P ≠ 0) :
    (parts i P).natDegree = degreeOf i P :=
  le_antisymm (parts_degree i P) (Polynomial.le_natDegree_of_ne_zero (part_exists i hn))
end Iris71.Line
end
end

/- IrisLineSlice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
def specialize (a : XField) : Law →+* Law :=
  (Polynomial.evalRingHom (C a)).comp (parts 0).toRingHom
def atSite (H : Law) (a : XField) (n : ℕ) : Law :=
  specialize a ((parts 1 H).coeff n)
theorem spec_C (a b : XField) : specialize a (C b) = C b :=
  by rw [specialize,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom,parts_free (degreeOf_C ..),Polynomial.coe_evalRingHom,Polynomial.eval_C]
theorem spec_X (a : XField) (j : Fin 4) :
    specialize a (MvPolynomial.X j) = if j = 0 then C a else MvPolynomial.X j := by
  by_cases h : j = 0 <;> simp [specialize,parts,h]
theorem spec_degree (a : XField) (i : Fin 4) (H : Law) :
    degreeOf i (specialize a H) ≤ if i = 0 then 0 else degreeOf i H := by
  change degreeOf i ((parts 0 H).eval _) ≤ _
  rw [Polynomial.eval_eq_sum_range]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun k _ =>
    (degreeOf_mul_le ..).trans ?_)
  rw [← map_pow,degreeOf_C,add_zero]
  split
  next h => subst i; exact (parts_clean ..).le
  exact parts_other ..
theorem site_free (H : Law) (a : XField) (n : ℕ) :
    degreeOf 0 (atSite H a n) = 0 ∧ degreeOf 1 (atSite H a n) = 0 := by
  unfold atSite
  exact ⟨Nat.eq_zero_of_le_zero (spec_degree _ 0 _),
    Nat.eq_zero_of_le_zero ((spec_degree _ 1 _).trans_eq (by simp [parts_clean]))⟩
theorem site_height (H : Law) (a : XField) (n : ℕ) :
    degreeOf 2 (atSite H a n) ≤ degreeOf 2 H :=
  (spec_degree a 2 _).trans (by rw [ite_eq_right (by decide)]; exact parts_other ..)
theorem somewhere {P : Polynomial Law} (hp : P ≠ 0) : ∃ a : XField, P.eval (C a) ≠ 0 := by
  by_contra! h
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  let _ : Infinite XField := Infinite.of_injective _ (RatFunc.algebraMap_injective K1_14.L)
  exact (Set.infinite_range_of_injective
    (C_injective _ _ : Function.Injective (C : XField →+* Law))).mono (by
      rintro _ ⟨a,rfl⟩;exact h a)
theorem two_sites (hn : H ≠ 0) (hy : degreeOf 1 H = 3) :
    ∃ a b : XField, b ≠ a ∧ atSite H a 3 ≠ 0 ∧ atSite H b 3 ≠ 0 := by
  let P := parts 0 ((parts 1 H).coeff 3)
  have hp : P ≠ 0 := by
    intro h
    apply part_exists 1 hn
    rw [hy,←parts_at 0 ((parts 1 H).coeff 3),show parts 0 _ = 0 from h,Polynomial.eval_zero]
  obtain ⟨a,ha⟩ := somewhere hp
  obtain ⟨b,hb⟩ := somewhere (mul_ne_zero hp (Polynomial.X_sub_C_ne_zero (C a)))
  rw [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hb
  exact ⟨a,b,fun h => sub_ne_zero.mp (right_ne_zero_of_mul hb) (congrArg C h),ha,
    left_ne_zero_of_mul hb⟩
end Iris71.Line
end
end

/- IrisLineStem -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
def rootAt (ρ : Law →+* T) (a : XField) (c d : T) := c * ρ (C a) + d
def lineMap (ρ : Law →+* T) (v w : T) : Law →+* T :=
  eval₂Hom (ρ.comp MvPolynomial.C)
    ![v,w,ρ (MvPolynomial.X 2),ρ (MvPolynomial.X 3)]
theorem specialize_eval (ρ : Law →+* T) (a : XField) (w : T) (H : Law) :
    (parts 1 H).eval₂ (ρ.comp (specialize a)) w = lineMap ρ (ρ (C a)) w H := by
  have he : (Polynomial.eval₂RingHom (ρ.comp (specialize a)) w).comp
      (parts 1).toRingHom = lineMap ρ (ρ (C a)) w := by
    ext i
    · simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        parts_free (degreeOf_C ..),Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,spec_C,
        lineMap,eval₂Hom_C]
    fin_cases i <;> simp [lineMap,parts,spec_X]
  exact DFunLike.congr_fun he H
def stem (H : Law) (a : XField) (i j : Fin 3) : Law :=
  if i = 2 then -atSite H a j else if j.val = i.val+1 then atSite H a 3 else 0
theorem stem_eval (hy : degreeOf 1 H = 3)
    (h : ∀ u : T, lineMap ρ u (c*u+d) H = 0) (a : XField) (i : Fin 3) :
    (∑ j : Fin 3, ρ (stem H a i j) * (rootAt ρ a c d)^j.val) =
      ρ (atSite H a 3) * rootAt ρ a c d * (rootAt ρ a c d)^i.val := by
  have hh := h (ρ (C a))
  rw [← specialize_eval,Polynomial.eval₂_eq_sum_range' _ (n:=4)
    ((parts_degree 1 H).trans_lt (by omega))] at hh
  change (∑ j ∈ range 4, ρ (atSite H a j) * (rootAt ρ a c d)^j) = 0 at hh
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero] at hh
  fin_cases i <;> simp [Fin.sum_univ_three,stem]
  · ring
  · linear_combination -hh
end Iris71.Line
end
end

/- IrisLineMatrix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
abbrev Pair := Fin 3 × Fin 3
def lead (H : Law) (a b : XField) :=
  (C b-C a) * atSite H a 3 * atSite H b 3
def side (H : Law) (a b : XField) (i j : Pair) : Law :=
  if j.2 = i.2 then (C b-MvPolynomial.X 0)*atSite H b 3*stem H a i.1 j.1 else 0
def traceAt (H : Law) (a b : XField) (i j : Pair) :=
  side H a b i j - side H b a i.swap j.swap
def block (H : Law) (a b : XField) : Matrix Pair Pair Law :=
  Matrix.of fun i j => (if j = i then lead H a b * MvPolynomial.X 1 else 0) - traceAt H a b i j
def pairVec (u v : T) (i : Pair) := u^i.1.val * v^i.2.val
theorem side_sum (ρ : Law →+* T) (u v : T) (H : Law) (a b : XField) (i : Pair) :
    ∑ j : Pair, ρ (side H a b i j) * pairVec u v j =
      (ρ (C b)-ρ (MvPolynomial.X 0))*ρ (atSite H b 3)*
      (∑ j : Fin 3, ρ (stem H a i.1 j)*u^j.val)*v^i.2.val := by
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  simp [side,pairVec,ite_mul,apply_ite]
  ring
theorem swap_sum (ρ : Law →+* T) (u v : T) (H : Law) (a b : XField) (i : Pair) :
    ∑ j : Pair, ρ (side H b a i.swap j.swap) * pairVec u v j =
    ∑ j : Pair, ρ (side H b a i.swap j) * pairVec v u j := by
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin 3) (Fin 3))
    (fun j : Pair => ρ (side H b a i.swap j) * pairVec v u j)]
  apply sum_congr rfl
  intro j _
  simp [pairVec,mul_comm]
theorem vanish (hy : degreeOf 1 H = 3) (a b : XField)
    (h : OnLine H ρ) : ρ (block H a b).det = 0 := by
  obtain ⟨c,d,he,h⟩ := h
  have hs (w : XField) := stem_eval (ρ:=ρ) (c:=c) (d:=d) hy h w
  let s := rootAt ρ a c d
  let t := rootAt ρ b c d
  rw [RingHom.map_det,← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨pairVec s t,fun h => ?_,?_⟩
  · have hh := congrFun h (0,0)
    simp [pairVec] at hh
  ext i
  simp only [Matrix.mulVec,dotProduct,RingHom.mapMatrix_apply,Matrix.map_apply,
    block,Matrix.of_apply,traceAt,map_sub,sub_mul,sum_sub_distrib,Pi.zero_apply]
  rw [swap_sum,side_sum,side_sum]
  have hb : (∑ j : Pair, ρ (if j = i then lead H a b * MvPolynomial.X 1 else 0)*pairVec s t j)
      = ρ (lead H a b * MvPolynomial.X 1)*pairVec s t i := by simp [ite_mul,apply_ite]
  rw [hb]
  change _ - (_ * (∑ j : Fin 3, ρ (stem H a i.1 j)*s^j.val)*_ -
     _ * (∑ j : Fin 3, ρ (stem H b i.swap.1 j)*t^j.val)*_) = 0
  rw [show (∑ j : Fin 3, ρ (stem H a i.1 j)*s^j.val) = ρ (atSite H a 3)*s*s^i.1.val
        from hs a i.1,
      show (∑ j : Fin 3, ρ (stem H b i.swap.1 j)*t^j.val) = ρ (atSite H b 3)*t*t^i.swap.1.val
        from hs b i.swap.1]
  simp only [lead,map_mul,map_sub,he,pairVec,s,t,rootAt,Prod.fst_swap,Prod.snd_swap]
  ring
end Iris71.Line
end
end

/- IrisLineDegree -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
variable {x y s x' y' s' : ℕ}
structure Cap (H : Law) (x y s : ℕ) : Prop where
  jet : jetDegree H ≤ x
  slope : degreeOf 1 H ≤ y
  tag : degreeOf 2 H ≤ s
theorem Cap.of_degrees (hx : degreeOf 0 H ≤ x) (hy : degreeOf 1 H ≤ y)
    (hs : degreeOf 2 H ≤ s) : Cap H (x+y) y s :=
  ⟨jetDegree_le fun d hd => Nat.add_le_add (degreeOf_le_iff.mp hx _ hd)
    (degreeOf_le_iff.mp hy _ hd),hy,hs⟩
theorem Cap.relax (h : Cap H x y s) (hx : x ≤ x') (hy : y ≤ y') (hs : s ≤ s') :
    Cap H x' y' s' := ⟨h.jet.trans hx,h.slope.trans hy,h.tag.trans hs⟩
theorem Cap.C (a : XField) : Cap (MvPolynomial.C a) 0 0 0 :=
  Cap.of_degrees (degreeOf_C ..).le (degreeOf_C ..).le (degreeOf_C ..).le
theorem Cap.zero (x y s : ℕ) : Cap 0 x y s := by
  rw [←map_zero (MvPolynomial.C : XField →+* Law)]
  exact (Cap.C _).relax (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
theorem Cap.sub (h : Cap H x y s) (g : Cap F x y s) : Cap (H-F) x y s := by
  refine ⟨jetDegree_le ?_,(degreeOf_sub_le ..).trans (max_le h.slope g.slope),
    (degreeOf_sub_le ..).trans (max_le h.tag g.tag)⟩
  intro d hd
  rcases mem_union.mp (support_sub _ _ _ hd) with hh|hh
  · exact (jet_index hh).trans h.jet
  exact (jet_index hh).trans g.jet
theorem Cap.mul (h : Cap H x y s) (g : Cap F x' y' s') :
    Cap (H*F) (x+x') (y+y') (s+s') :=
  ⟨(weightedTotalDegree_mul_le ..).trans (Nat.add_le_add h.jet g.jet),
   (degreeOf_mul_le ..).trans (Nat.add_le_add h.slope g.slope),
   (degreeOf_mul_le ..).trans (Nat.add_le_add h.tag g.tag)⟩
theorem Cap.sum {ι : Type} {t : Finset ι} {f : ι → Law}
    (h : ∀ i ∈ t, Cap (f i) x y s) : Cap (∑ i ∈ t, f i) x y s := by
  refine ⟨jetDegree_le ?_,(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi =>
    (h i hi).slope),(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi => (h i hi).tag)⟩
  intro d hd
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (support_sum hd)
  exact (jet_index he).trans (h i hi).jet
theorem Cap.prod {ι : Type} (t : Finset ι) {f : ι → Law}
    (h : ∀ i, Cap (f i) x y s) :
    Cap (∏ i ∈ t, f i) (x*t.card) (y*t.card) (s*t.card) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,card_empty,Nat.mul_zero]
    simpa only [map_one] using Cap.C 1
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      mul_comm]
    exact ih.mul (h i)
theorem site_cap (hh : degreeOf 2 H ≤ 11000) (a : XField) (n : ℕ) :
    Cap (atSite H a n) 0 0 11000 :=
  Cap.of_degrees (site_free ..).1.le (site_free ..).2.le ((site_height ..).trans hh)
theorem stem_cap (hh : degreeOf 2 H ≤ 11000) (a : XField) (i j : Fin 3) :
    Cap (stem H a i j) 0 0 11000 := by
  unfold stem
  split
  · rw [←zero_sub];exact (Cap.zero ..).sub (site_cap hh ..)
  split
  · exact site_cap hh ..
  exact Cap.zero ..
theorem lead_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) :
    Cap (lead H a b) 0 0 22000 :=
  (((Cap.C b).sub (Cap.C a)).mul (site_cap hh ..)).mul (site_cap hh ..)
theorem side_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (side H a b i j) 1 0 22000 := by
  have hx : Cap (MvPolynomial.X 0) 1 0 0 :=
    Cap.of_degrees (degreeOf_X_self 0).le (degreeOf_X_of_ne (by decide)).le
      (degreeOf_X_of_ne (by decide)).le
  unfold side
  split
  · exact ((((Cap.C b).relax (by decide) le_rfl le_rfl).sub hx).mul
      (site_cap hh ..)).mul (stem_cap hh ..)
  exact Cap.zero ..
theorem trace_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (traceAt H a b i j) 1 0 22000 :=
  (side_cap hh ..).sub (side_cap hh ..)
theorem block_cap (hh : degreeOf 2 H ≤ 11000) (a b : XField) (i j : Pair) :
    Cap (block H a b i j) 1 1 22000 := by
  have hy : Cap (MvPolynomial.X 1) 1 1 0 :=
    Cap.of_degrees (degreeOf_X_of_ne (by decide)).le (degreeOf_X_self 1).le
      (degreeOf_X_of_ne (by decide)).le
  rw [block,Matrix.of_apply]
  refine Cap.sub ?_ ((trace_cap hh ..).relax le_rfl (by decide) le_rfl)
  split
  · exact (lead_cap hh ..).mul hy
  exact Cap.zero ..
end Iris71.Line
end
end

/- IrisLineDet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
variable {x y s x' y' s' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem integer_cap (z : ℤ) : Cap (z:Law) 0 0 0 := by
  simpa only [map_intCast] using Cap.C (z:XField)
theorem det_cap {M : Matrix ι ι Law} (h : ∀ i j, Cap (M i j) 1 1 22000) :
    Cap M.det (Fintype.card ι) (Fintype.card ι) (22000*Fintype.card ι) := by
  rw [Matrix.det_apply']
  apply Cap.sum
  intro σ _
  simpa only [card_univ,Nat.one_mul,Nat.zero_add] using
    (integer_cap (Equiv.Perm.sign σ)).mul
      (Cap.prod (f:=fun i => M (σ i) i) univ (fun i => h _ _))
theorem diagonal_degree {M : Matrix ι ι Law}
    (hd : ∀ i, degreeOf 1 (M i i) = 1) (hoff : ∀ i j, i ≠ j → degreeOf 1 (M i j) = 0) :
    degreeOf 1 M.det = Fintype.card ι := by
  have hne (i : ι) : M i i ≠ 0 := by
    intro h
    have := hd i
    rw [h,degreeOf_zero] at this
    contradiction
  have he : degreeOf 1 (∏ i, M i i) = Fintype.card ι := by
    rw [degreeOf_prod_eq _ _ (fun i _ => hne i)]
    simp [hd]
  let term (σ : Equiv.Perm ι) := ((Equiv.Perm.sign σ : ℤ) : Law) * ∏ i, M (σ i) i
  have h₁ : degreeOf 1 (term 1) = Fintype.card ι := by simpa [term] using he
  have hp (σ : Equiv.Perm ι) (hs : σ ≠ 1) :
      degreeOf 1 (term σ) < Fintype.card ι := by
    have hx := (integer_cap (Equiv.Perm.sign σ : ℤ)).slope
    unfold term
    apply (degreeOf_mul_le ..).trans_lt
    rw [Nat.eq_zero_of_le_zero hx,zero_add]
    refine (degreeOf_prod_le ..).trans_lt ?_
    have hh : ∑ i : ι, degreeOf 1 (M (σ i) i) < ∑ _ : ι, 1 := by
      apply sum_lt_sum
      · intro i _
        by_cases h : σ i = i
        · rw [h,hd]
        rw [hoff _ _ h];decide
      obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! hh
        exact hs (Equiv.ext hh)
      exact ⟨i,mem_univ _,by rw [hoff _ _ hi];decide⟩
    simpa using hh
  by_cases hn : Nonempty ι
  · have hpos : 0 < Fintype.card ι := Fintype.card_pos
    have ht : degreeOf 1 (∑ σ ∈ univ.erase (1:Equiv.Perm ι), term σ) < degreeOf 1 (term 1) := by
      rw [h₁]
      refine (degreeOf_sum_le ..).trans_lt (lt_of_le_of_lt ?_ (show Fintype.card ι-1 < Fintype.card ι by omega))
      exact Finset.sup_le fun σ hs => Nat.le_sub_one_of_lt (hp σ (mem_erase.mp hs).1)
    rw [Matrix.det_apply']
    change degreeOf 1 (∑ σ, term σ) = _
    rw [← add_sum_erase _ _ (mem_univ (1:Equiv.Perm ι)),degreeOf_add_eq_of_degreeOf_lt ht,h₁]
  let _ : IsEmpty ι := not_nonempty_iff.mp hn
  simp
theorem lead_ne (ha : atSite H a 3 ≠ 0) (hb : atSite H b 3 ≠ 0) (hab : b ≠ a) :
    lead H a b ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h => hab (C_injective _ _ h))) ha) hb
theorem block_degree (hh : degreeOf 2 H ≤ 11000)
    (ha : atSite H a 3 ≠ 0) (hb : atSite H b 3 ≠ 0) (hab : b ≠ a) :
    degreeOf 1 (block H a b).det = 9 := by
  rw [show 9 = Fintype.card Pair by simp [Pair]]
  apply diagonal_degree
  · intro i
    rw [block,Matrix.of_apply,ite_eq_left rfl,sub_eq_add_neg]
    have hl : degreeOf 1 (lead H a b * MvPolynomial.X 1) = 1 := by
      rw [degreeOf_mul_eq (lead_ne ha hb hab) (X_ne_zero _),
        Nat.eq_zero_of_le_zero (lead_cap hh a b).slope,degreeOf_X_self]
    rw [degreeOf_add_eq_of_degreeOf_lt,hl]
    rw [degreeOf_neg,hl]
    exact (trace_cap hh ..).slope.trans_lt (by decide)
  intro i j h
  rw [block,Matrix.of_apply,ite_eq_right h.symm,zero_sub,degreeOf_neg]
  exact Nat.eq_zero_of_le_zero (trace_cap hh ..).slope
end Iris71.Line
end
end

/- IrisLineReady -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Line
open Quartz71 Finset MvPolynomial
open scoped Classical
variable {H F J : Law} {i : Fin 4} {a b : XField} {n : ℕ}
variable {T : Type} [Field T] {ρ : Law →+* T} {c d : T}
theorem slope_le_jet (H : Law) : degreeOf 1 H ≤ jetDegree H :=
  degreeOf_le_iff.mpr fun e he => (Nat.le_add_left _ _).trans (jet_index he)
theorem exceeds (hx : jetDegree H = 5) (hy : degreeOf 1 H = 3)
    (ht : jetDegree F ≤ 9) (hu : degreeOf 1 F = 9) : ¬ H ∣ F := by
  have hn : F ≠ 0 := by rintro rfl; simp at hu
  rintro ⟨Q,rfl⟩
  have hh := left_ne_zero_of_mul hn
  have hq := right_ne_zero_of_mul hn
  have he : jetDegree (H*Q) = jetDegree H + jetDegree Q :=
    weightedTotalDegree_mul _ H Q hh hq
  rw [degreeOf_mul_eq hh hq] at hu
  have hs := slope_le_jet Q
  omega
theorem line_law : Quartz71.LineLaw := by
  intro H hi hx hy hh
  obtain ⟨a,b,hab,ha,hb⟩ := two_sites hi.ne_zero hy
  have hc := det_cap (block_cap hh a b)
  rw [show Fintype.card Pair = 9 by simp [Pair]] at hc
  have hd := block_degree hh ha hb hab
  refine ⟨_,exceeds hx hy hc.jet hd,hd.trans_le (by decide),hc.tag.trans (by decide),?_⟩
  intro T _ ρ h
  exact vanish hy a b h
end Iris71.Line
end
end

/- QuartzTinyReady -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71
open Iris71.Geo Iris71.Geo.Radial
open MvPolynomial
theorem tiny_small {d y : ℕ} (h : 0 < tinyFee d y) : Pressure.Tiny.Small d y := by
  unfold Pressure.Tiny.Small
  unfold tinyFee at h
  split at h <;> omega
theorem tinyLinear : Iris71.Geo.Radial.TinyLinear := by
  intro P c z E F H g s Γ t h ι κ I D sh cv host _ _ q b _ hb ha _ hp
  obtain ⟨G,l⟩ := Slope.represent b.lift b.proportional q host.labels
  obtain ⟨_,_,_,_,_,u,_⟩ := host.packet.input host.tuning.low host.tuning.high
  have hs : Pressure.Tiny.Small (jetDegree G) (degreeOf 1 G) := by
    rw [l.width,l.slope];exact tiny_small hp
  have hc := Pressure.Tiny.direct Iris71.Line.line_law u host.sample l.irred hs
    (l.first.trans_le ha) hb l.second.le l.samples
  rw [l.slope] at hc
  exact hc
end Quartz71
end
