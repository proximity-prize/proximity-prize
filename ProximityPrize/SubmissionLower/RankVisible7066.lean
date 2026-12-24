import ProximityPrize.SubmissionLower.FractionGrant7063

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Rect.Ladder
noncomputable section
open Finset MvPolynomial
open scoped Classical BigOperators
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface
open Koala7000.StaticDiff (zCoeff sum_zCoeff_eq)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Koala7000.FloorBeforeFrob (cap4OfPoly5)
open LocalCount
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D w a b ss tt n t v r τ : ℕ} {x : Jets5} {f : Poly5} {p : Poly4} {γ : K}
  {V : Ideal Poly5} {J : Ideal Jets5} {c : Cap4}

lemma mix_sum {ι : Type} (s : Finset ι) (u : ι → Jets5) (i j : ℕ) :
    mix i j (∑ k ∈ s, u k) = ∑ k ∈ s, mix i j (u k) := by
  have h (l : Fin 5) (m : ℕ) (v : ι → Jets5) :
      (pderiv l)^[m] (∑ k ∈ s, v k) = ∑ k ∈ s, (pderiv l)^[m] (v k) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply',ih,map_sum]
  unfold mix
  rw [h,h]

lemma no_mix (hh : ¬Visible f V) (i j : ℕ) : mix i j (pack BaseField f) ∈ liftIdeal V := by
  have hz (k l : ℕ) (hl : l ∈ range ((f.coeff k).degreeOf 3+1)) :
      base (zCoeff l (f.coeff k)) ∈ liftIdeal V := by
    rw [base,mem_pack]
    exact Classical.byContradiction (fun h => hh ⟨k,l,Nat.le_of_lt_succ (mem_range.mp hl),h⟩)
  rw [f.as_sum_range_C_mul_X_pow,map_sum,mix_sum]
  apply Ideal.sum_mem
  intro k _
  rw [map_mul,←sum_zCoeff_eq (f.coeff k),map_sum,map_sum,sum_mul,mix_sum]
  apply Ideal.sum_mem
  intro l hl
  rw [map_mul,map_mul,mul_assoc]
  have h4 : pderiv 4 (base (zCoeff l (f.coeff k))) = 0 := by
    rw [base,pack_v,Polynomial.derivative_C,map_zero]
  rw [mul_static (base_zCoeff l (f.coeff k)) h4]
  exact Ideal.mul_mem_right _ _ (hz k l hl)

lemma mix_detect (hh : Visible f V) (hp : V.IsPrime) (hf : Size f (c,a) b)
    (ha : a < p7000) (hb : b < p7000) :
    ∃ i j, mix i j (pack BaseField f) ∉ liftIdeal V := by
  obtain ⟨k,hk⟩ := hh
  obtain ⟨i,hi⟩ := hk.detect hp ((slice_degree (hf.cap k)).trans_lt ha)
  have hw : (liftIdeal V).IsPrime := Ideal.map_isPrime_of_equiv _
  have hN : f.natDegree+1 ≤ p7000 := hf.deg.trans_lt hb
  have hle : k ≤ f.natDegree := by
    by_contra! he
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt he,base,map_zero,map_zero,
      Function.iterate_fixed (map_zero (pderiv 3 : Derivation BaseField Jets5 Jets5))] at hi
    exact hi (Ideal.zero_mem _)
  let g := fun l : Fin (f.natDegree+1) => mix i 0 (base (f.coeff l.val))
  have h4 (l : Fin (f.natDegree+1)) : pderiv 4 (g l) = 0 := by
    unfold g
    rw [dmix,base,pack_v,Polynomial.derivative_C,map_zero,mix,Function.iterate_zero_apply,
      Function.iterate_fixed (map_zero (pderiv 3 : Derivation BaseField Jets5 Jets5))]
  have hx (ii l : ℕ) (y : Jets5) :
      mix ii 0 (MvPolynomial.X 4 ^ l * y) = MvPolynomial.X 4 ^ l * mix ii 0 y := by
    have hz : pderiv 3 (MvPolynomial.X 4 ^ l : Jets5) = 0 := by
      rw [pderiv_pow,pderiv_X_of_ne (by decide : (4:Fin 5) ≠ 3)]
      simp
    induction ii with
    | zero => rfl
    | succ i ih => rw [←z_mix,ih,pderiv_mul,hz,zero_mul,zero_add,z_mix]
  have hs : (∑ l : Fin (f.natDegree+1), MvPolynomial.X 4 ^ l.val * g l) = mix i 0 (pack BaseField f) := by
    unfold g
    rw [Fin.sum_univ_eq_sum_range (fun l => MvPolynomial.X 4 ^ l * mix i 0 (base (f.coeff l)))]
    conv_rhs => rw [f.as_sum_range_C_mul_X_pow,map_sum,mix_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_mul,map_pow,pack_X,mul_comm _ (MvPolynomial.X 4 ^ l),hx]
  have hv (j : ℕ) : (pderiv 4)^[j] (mix i 0 (pack BaseField f)) = mix i j (pack BaseField f) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,v_mix]
  by_contra! hn
  exact hi (extract_all (t:=4) hw hN g h4 (fun j => by rw [hs,hv];exact hn i j)
    ⟨k,Nat.lt_succ_of_le hle⟩)

lemma reserve.derivatives (h : reserve J τ t v x) (l : List (Fin 5))
    (hv : τ*wordWt 1 l + n ≤ v) : reserve J τ t n (iterateD l x) := by
  intro i j d hd
  have he := h i j (wordWt 1 l+d) (by rw [Nat.mul_add];omega)
  have commute (k : List (Fin 5)) :
      iterateD k (mix i j x) = mix i j (iterateD k x) := by
    induction k with
    | nil => rfl
    | cons u k ih => rw [iterateD,iterateD,ih,dmix]
  intro k hk
  rw [←commute,←iterateD_append]
  apply he
  rw [wordWt_append]
  omega

variable {s : Split M F D w a b τ v}

lemma split_size (s : Split M F D w a b τ v) :
    Size (Polynomial.C s.S * s.f) (cutBox D w a) b := by
  constructor
  · rw [Polynomial.natDegree_C_mul (p:=s.f) s.sn]
    exact s.szf.deg
  intro j
  rw [Polynomial.coeff_C_mul]
  apply hasCap4_mono _ (hasCap4_mul (hasCap4_exactCap4 s.sz) (s.szf.cap j))
  exact ⟨s.total,by simp [addClass4]⟩

lemma split_lit (h : Room (Slim.box D w)) (ht : 0 < τ) (htt : 0 < tt)
    (hprice : τ*tt ≤ ss*(3*M.overhead.toNat)) (hl : v < p7000)
    (hn : τ*r+(3*M.overhead.toNat)*n ≤ v)
    (ha : a < p7000) (hb : b < p7000) (hg : s.good r γ) :
    Lit (denseFrac M F Γ (cutBox D w a) b ss tt (tt*n)) (mark M F γ) := by
  have hcap : leCap4 (exactCap4 s.S) (Slim.box D w) := by
    have hs := s.total
    simp only [leCap4,addCap4] at hs ⊢
    omega
  have hr := (Nat.le_mul_of_pos_left r ht).trans_lt (((Nat.le_add_right _ _).trans hn).trans_lt hl)
  have hp := locate h s.sn (s.cap hcap) s.fac hg.1 hr
  have hP : (mark M F γ).IsPrime := point_prime _ _
  have hJ : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  have h3 : pderiv 3 (base s.S) = 0 := by
    change pderiv (3:Fin 4).castSucc (base s.S) = 0
    rw [deriv_base,pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero (slice_degree (s.cap hcap))),
      base,map_zero,map_zero]
  have h4 : pderiv 4 (base s.S) = 0 := by rw [base,pack_v,Polynomial.derivative_C,map_zero]
  by_contra hz
  have hu : reserve (liftIdeal (mark M F γ)) 1 0 r (base s.S * pack BaseField s.f) := by
    intro i j d hd l hll
    simp only [one_mul,zero_mul,add_zero] at hd
    have hlen : wordWt 1 l ≤ r := (Nat.le_of_lt_succ hll).trans hd
    let z := partials l (Polynomial.C s.S * s.f)
    have hdense : z ∈ denseFrac M F Γ (cutBox D w a) b ss tt (tt*n) := by
      refine ⟨partials_size (split_size s) _,?_⟩
      intro κ hκ
      unfold z
      rw [packed_partials,map_mul]
      exact (((s.credit κ hκ).derivatives l
        ((Nat.add_le_add_right (Nat.mul_le_mul_left τ hlen) _).trans hn)).changeFrac htt hprice).uniformFrac
    have hh := no_mix (fun h => hz ⟨z,hdense,h⟩) i j
    unfold z at hh
    rw [packed_partials,map_mul] at hh
    suffices commute : ∀ u : List (Fin 5), iterateD u (mix i j (base s.S * pack BaseField s.f)) =
        mix i j (iterateD u (base s.S * pack BaseField s.f)) from (commute l).symm ▸ hh
    intro u
    induction u with
    | nil => rfl
    | cons a u ih => rw [iterateD,iterateD,ih,dmix]
  have hx := hu.drop (r:=r) (v:=0) hJ h3 h4 (by decide) hp (by simp) hr
  obtain ⟨i,j,hv⟩ := mix_detect hg.2 hP s.szf ha hb
  exact hv ((hx i j 0 (by simp)).here (by decide))

end
end Koala7054.Rect.Ladder
