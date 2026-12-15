import ProximityPrize.SubmissionLower.Jet4_Subcase2bCore
import ProximityPrize.SubmissionLower.Assemble

/-!
# Low-window prices at 6979, allocation 01, §9

The mixed intersection estimate is an explicit geometric input. All order tests below
refer to the same native primes. The scalar bank and all iteration bounds use the
four-jet support at contact 24000. No message predicate for an earlier score is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Koala6979.Part41
noncomputable section

open MvPolynomial Finset
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore

abbrev Jets (F:Type*) [Field F]:=MvPolynomial (Fin 4) F

def bank:Shape:= ⟨32160,13920,4320⟩

/-- Chamber enlargement for an actual equation. -/
def ch (s:Shape):Shape:= ⟨max s.b s.j,s.j,s.t⟩

/-- A bound can be clipped even when its last two entries are incompatible. -/
def clip (s:Shape):Shape:= ⟨max s.b s.j,s.j,min s.t (s.j / 3)⟩

def chart (s:Shape):Shape:=
  let j:=max s.j (3 * s.t + 3)
  ⟨max s.b j,j,s.t⟩

def residual (s:Shape) (d:ℕ):Shape:=
  ⟨32160 - d * s.b,13920 - d * s.j,4320 - d * s.t⟩

variable {F ι:Type*} [Field F]

private theorem index_lower (f:Jets F):3 * (shape4 f).t ≤ (shape4 f).j:=by
  by_cases h:f.support.Nonempty
  · obtain ⟨m,hm,he⟩:=Finset.exists_mem_eq_sup f.support h (fun m => m 3)
    change 3 * f.degreeOf 3 ≤ f.weightedTotalDegree (fun i => i.val)
    rw [degreeOf_eq_sup,he]
    refine le_trans ?_ (Finset.le_sup
      (f:=fun e:Fin 4 →₀ ℕ => Finsupp.weight (fun i:Fin 4 => i.val) e) hm)
    rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _ => by simp),
      Fin.sum_univ_four]
    simp only [smul_eq_mul,Fin.val_zero,Fin.val_one,Fin.val_two]
    omega
  · have hf:=MvPolynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    simp [hf,shape4]

private theorem ch_le_clip {f:Jets F} {s:Shape} (hf:InBox (shape4 f) s) :
    InBox (ch (shape4 f)) (clip s):=by
  have hi:=index_lower f
  simp only [InBox,ch,clip] at hf ⊢
  omega

private theorem shape_pow {f:Jets F} (hf:f ≠ 0) (d:ℕ) :
    (shape4 (f ^ d)).b = d * (shape4 f).b ∧
    (shape4 (f ^ d)).j = d * (shape4 f).j ∧
    (shape4 (f ^ d)).t = d * (shape4 f).t:=by
  induction d with
  | zero => simp [shape4,weightedTotalDegree,support_one]
  | succ d ih =>
    rw [pow_succ]
    obtain ⟨hb,hj,ht⟩:=shape4_mul_eq (pow_ne_zero d hf) hf
    rw [hb,hj,ht,ih.1,ih.2.1,ih.2.2]
    simp [Nat.succ_mul]

private theorem deriv_box (j:Fin 4) {s:Shape} {f:Jets F}
    (hf:InBox (shape4 f) s):InBox (shape4 (pderiv j f)) s:=by
  unfold InBox at *
  rw [shape4_b_eq,shape4_j_eq,shape4_t_eq] at hf ⊢
  exact ⟨(weightedTotalDegree_pderiv_le _ j f).trans hf.1,
    (weightedTotalDegree_pderiv_le _ j f).trans hf.2.1,
    (weightedTotalDegree_pderiv_le _ j f).trans hf.2.2⟩

/-- The order lower bound is required only for nonzero arguments. In particular
the convention for the order of the zero polynomial is immaterial. -/
structure Surfaces (F ι:Type*) [Field F] where
  T:Finset ι
  P:ι → Ideal (Jets F)
  prime: ∀ i ∈ T,(P i).IsPrime
  w:ι → ℕ
  v:ι → Jets F → ℕ
  outside: ∀ i ∈ T,∀ f,f ∉ P i → v i f = 0
  order: ∀ (i:ι) (hi:i ∈ T) (r:ℕ) (f:Jets F),f ≠ 0 →
    @MemSymbolicPower 4 F _ (P i) (prime i hi) r f → r ≤ v i f

variable (D:Surfaces F ι)

def OnAll (r:ℕ) (f:Jets F):Prop:=
  ∀ (i:ι) (hi:i ∈ D.T),@MemSymbolicPower 4 F _ (D.P i) (D.prime i hi) r f

theorem onAll_mono {r s:ℕ} {f:Jets F} (hs:OnAll D s f) (h:r ≤ s) :
    OnAll D r f:=by
  intro i hi
  have _:=D.prime i hi
  have hs' :=hs i hi
  unfold MemSymbolicPower at hs' ⊢
  exact Ideal.pow_le_pow_right h hs'

theorem onAll_deriv {r:ℕ} {f:Jets F} (j:Fin 4) (hf:OnAll D (r + 1) f) :
    OnAll D r (pderiv j f):=by
  intro i hi
  have _:=D.prime i hi
  exact Koala6977.HigherDetect.pderiv_sym (P:=D.P i) (r:=r) (f:=f) j (hf i hi)

theorem iterate_preserves_box {f:Jets F} {s:Shape} (hbox:InBox (shape4 f) s)
    (j:Fin 4) {r n:ℕ} (h:OnAll D (r+n) f) :
    InBox (shape4 ((pderiv j)^[n] f)) s ∧ OnAll D r ((pderiv j)^[n] f):=by
  induction n generalizing r with
  | zero => exact ⟨hbox,h⟩
  | succ n ih =>
    have hs:=ih (r:=r+1) (by rwa [show r + 1 + n = r + (n+1) by omega])
    rw [Function.iterate_succ_apply']
    exact ⟨deriv_box j hs.1,onAll_deriv D j hs.2⟩

/-- A common early factor is a unit in each of the retained local rings. -/
theorem onAll_cancel {r:ℕ} {E q:Jets F} {d:ℕ}
    (hE: ∀ i ∈ D.T,E ∉ D.P i) (h:OnAll D r (E ^ d * q)) :
    OnAll D r q:=by
  intro i hi
  have _:=D.prime i hi
  obtain ⟨s,hs,hm⟩:= (Koala6977.HigherDetect.sym_iff
    (P:=D.P i) (r:=r) (f:=E ^ d * q)).mp (h i hi)
  have he:E ∈ (D.P i).primeCompl:=Ideal.mem_primeCompl_iff.mpr (hE i hi)
  exact (Koala6977.HigherDetect.sym_iff (P:=D.P i) (r:=r) (f:=q)).mpr
    ⟨s * E ^ d,(D.P i).primeCompl.mul_mem hs ((D.P i).primeCompl.pow_mem he d),
      by rwa [mul_assoc]⟩

section Differentiation
variable [CharP F K1.p]

private theorem cast_ne {n:ℕ} (h:0 < n) (hp:n < K1.p): (n:F) ≠ 0:=by
  intro hz
  exact (not_le_of_gt hp) (Nat.le_of_dvd h ((CharP.cast_eq_zero_iff F K1.p n).mp hz))

theorem proper_partial {f:Jets F} (hf:f ≠ 0) (j:Fin 4)
    (hj:0 < f.degreeOf j) (hp:f.degreeOf j < K1.p) :
    ¬ f ∣ pderiv j f:=by
  have hn:=pderiv_ne_zero_of_natCast_ne_zero j f (cast_ne hj hp)
  have hd:=degreeOf_pderiv_le_sub_one j f
  rintro ⟨g,h⟩
  have hg:g ≠ 0:=fun hz => hn (by rw [h,hz,mul_zero])
  rw [h,degreeOf_mul_eq hf hg] at hd
  omega

/-- Differentiating exactly to the multiplicity gives a proper cut. The induction
keeps the residual coefficient prime to f after each differentiation. -/
theorem exact_partial {f:Jets F} (hf:Irreducible f) (j:Fin 4)
    (hsep: ¬ f ∣ pderiv j f) {a:ℕ} (ha:a < K1.p) {g:Jets F} (hg: ¬ f ∣ g) :
    ¬ f ∣ (pderiv j)^[a] (f ^ a * g):=by
  induction a generalizing g with
  | zero => simpa using hg
  | succ a ih =>
    let c:Jets F:= ((a + 1:ℕ):Jets F)
    have hc:IsUnit c:=by
      dsimp only [c]
      rw [← map_natCast (C:F →+* Jets F)]
      exact (isUnit_iff_ne_zero.mpr (cast_ne (Nat.succ_pos a) ha)).map C
    let b:=c * (pderiv j f * g) + f * pderiv j g
    have hb: ¬ f ∣ b:=by
      intro h
      have h' := (dvd_add_left (dvd_mul_right f (pderiv j g))).mp h
      exact (hf.prime.dvd_or_dvd (hc.dvd_mul_left.mp h')).elim hsep hg
    have he:pderiv j (f ^ (a+1) * g) = f ^ a * b:=by
      rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel,pow_succ f a]
      dsimp only [b,c]
      ring
    rw [Function.iterate_succ_apply,he]
    exact ih (Nat.lt_of_succ_lt ha) hb

/-- Divide *before* differentiating. The exponent a is the true f-order of W.
The certified delay need only be a lower bound. There is no assumption that
the order of f along a retained prime is one. -/
theorem derivative_companion {f W E:Jets F} {a d r:ℕ}
    (hf:Irreducible f) (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p)
    (hW:InBox (shape4 W) bank) (hm:OnAll D (r+a) W)
    (hfa:f ^ a ∣ W) (hnext: ¬ f ^ (a+1) ∣ W)
    (hrel:IsRelPrime f E) (hE: ∀ i ∈ D.T,E ∉ D.P i) (hd:E ^ d ∣ W) :
    ∃ Q:Jets F,Q ≠ 0 ∧ IsRelPrime f Q ∧
      InBox (shape4 Q) (residual (shape4 E) d) ∧ OnAll D r Q:=by
  have hw0:W ≠ 0:=fun hz => hnext (by rw [hz]; exact dvd_zero _)
  have he0:E ≠ 0:=by
    intro hz
    exact hf.not_isUnit (hrel (dvd_refl f) (by rw [hz]; exact dvd_zero _))
  obtain ⟨R,hR⟩:=hd
  have hr0:R ≠ 0:=fun hz => hw0 (by rw [hR,hz,mul_zero])
  have hdiv' :f ^ a ∣ E ^ d * R:=by rwa [← hR]
  have hdiv:f ^ a ∣ R:=hrel.pow.dvd_of_dvd_mul_left hdiv'
  obtain ⟨g,hg⟩:=hdiv
  have hng: ¬ f ∣ g:=by
    rintro ⟨z,hz⟩
    apply hnext
    refine ⟨E ^ d * z,?_⟩
    rw [hR,hg,hz,pow_succ]
    ring
  have hg0:g ≠ 0:=fun hz => hng (by rw [hz]; exact dvd_zero _)
  have hsub:InBox (shape4 R) (residual (shape4 E) d):=by
    have hm' :=shape4_mul_eq (pow_ne_zero d he0) hr0
    rw [← hR] at hm'
    have he:=shape_pow he0 d
    simp only [InBox,bank,residual] at hW ⊢
    omega
  have ha:a < K1.p:=by
    have htR:= (shape4_mul_eq (pow_ne_zero a hf.ne_zero) hg0).2.2
    rw [← hg,(shape_pow hf.ne_zero a).2.2] at htR
    have hle:=Nat.mul_le_mul_left a ht
    have hb:=hsub.2.2
    change (shape4 R).t ≤ 4320 - d * (shape4 E).t at hb
    have:4320 < K1.p:=by decide
    omega
  have hnd: ¬ f ∣ (pderiv 3)^[a] R:=by
    rw [hg]
    exact exact_partial hf 3 (proper_partial hf.ne_zero 3 ht hp) ha hng
  refine ⟨(pderiv 3)^[a] R,fun hz => hnd (by rw [hz]; exact dvd_zero _),
    hf.isRelPrime_iff_not_dvd.mpr hnd,?_⟩
  have hcut:=onAll_cancel D hE (show OnAll D (r+a) (E ^ d * R) by rwa [← hR])
  exact iterate_preserves_box D hsub 3 hcut

end Differentiation

/-- Data for one common chart. The chart need not be a member of the pair. -/
def CommonChart (S:Finset ι) (c:Shape):Prop:=
  c.j ≤ c.b ∧ 1 ≤ c.t ∧ 3 * c.t + 3 ≤ c.j ∧
  ∃ g:Jets F,Irreducible g ∧ 1 ≤ (shape4 g).t ∧ (shape4 g).t < K1.p ∧
    InBox (shape4 g) c ∧ ∀ i ∈ S,g ∈ D.P i

/-- The unspecialized geometric input (9.1), restricted to this family. -/
def MixedPairs:Prop:=
  ∀ (S:Finset ι),S ⊆ D.T → ∀ c:Shape,CommonChart D S c →
    ∀ f q:Jets F,f ≠ 0 → q ≠ 0 → IsRelPrime f q →
    1920 * (∑ i ∈ S,D.v i f * D.v i q * D.w i) ≤
      B_A c (ch (shape4 f)) (ch (shape4 q))

def mass (S:Finset ι) (f:Jets F):ℕ:= ∑ i ∈ S,D.v i f * D.w i

theorem price_of_companion (hpair:MixedPairs D) {S:Finset ι} (hS:S ⊆ D.T)
    {c:Shape} (hc:CommonChart D S c) {f q:Jets F} (hf:f ≠ 0) (hq:q ≠ 0)
    (hrel:IsRelPrime f q) {s:Shape} (hb:InBox (shape4 q) s)
    {r:ℕ} (hr: ∀ (i:ι) (hi:i ∈ S),
      @MemSymbolicPower 4 F _ (D.P i) (D.prime i (hS hi)) r q) :
    1920 * r * mass D S f ≤ B_A c (ch (shape4 f)) (clip s):=by
  refine le_trans ?_ ((hpair S hS c hc f q hf hq hrel).trans
    (B_A_mono_right hc.1 hc.2.1 hc.2.2.1
      ⟨le_max_right _ _,index_lower f⟩ (ch_le_clip hb)))
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  unfold mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc,mul_comm r]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (D.order i (hS hi) r q hq (hr i hi)))

def through (f:Jets F):Finset ι:=by
  classical
  exact D.T.filter (fun i => f ∈ D.P i)

theorem mem_through {i:ι} {f:Jets F} :
    i ∈ through D f ↔ i ∈ D.T ∧ f ∈ D.P i:=by
  classical
  simp only [through,Finset.mem_filter]

theorem mass_through (f:Jets F):mass D (through D f) f = mass D D.T f:=by
  unfold mass
  refine Finset.sum_subset (fun _ hi => ((mem_through D).mp hi).1) ?_
  intro i hi hn
  have hout:f ∉ D.P i:=fun hin => hn ((mem_through D).mpr ⟨hi,hin⟩)
  rw [D.outside i hi f hout,zero_mul]

/-- Positive-top price, with the loss of three layers from allocation 01.
The optional division is by E^(e-10). One may take E=1 throughout. -/
theorem derivative_price [CharP F K1.p] (hpair:MixedPairs D)
    {f W E:Jets F} {a e l:ℕ}
    (hf:Irreducible f) (ht:0 < (shape4 f).t) (hp: (shape4 f).t < K1.p)
    (he:10 < e) (hl:a + e ≤ l) (hW:InBox (shape4 W) bank)
    (hm:OnAll D (l-3) W) (hfa:f ^ a ∣ W) (hnext: ¬ f ^ (a+1) ∣ W)
    (hrel:IsRelPrime f E) (hE: ∀ i ∈ D.T,E ∉ D.P i) (hd:E ^ (e-10) ∣ W) :
    1920 * (e-3) * mass D D.T f ≤
      B_A (chart (shape4 f)) (ch (shape4 f)) (clip (residual (shape4 E) (e-10))):=by
  obtain ⟨q,hq,hcop,hb,hr⟩:=derivative_companion D hf ht hp hW
    (onAll_mono D hm (show e-3+a ≤ l-3 by omega)) hfa hnext hrel hE hd
  have hsub:through D f ⊆ D.T:=fun _ hi => ((mem_through D).mp hi).1
  have hc:CommonChart D (through D f) (chart (shape4 f)):=
    ⟨le_max_right _ _,ht,le_max_right _ _,f,hf,ht,hp,
      ⟨le_max_left _ _,le_max_left _ _,le_rfl⟩,fun _ hi => ((mem_through D).mp hi).2⟩
  rw [← mass_through D f]
  exact price_of_companion D hpair hsub hc hf.ne_zero hq hcop hb
    (fun i hi => hr i (hsub hi))

/-- One common companion is charged across a disjoint assignment of the surface
indices to charts. The exponent u is paid before adding the chart costs. -/
theorem price_on_charts {κ:Type*} [DecidableEq ι] (hpair:MixedPairs D)
    (A:Finset κ) (part:κ → Finset ι) (c:κ → Shape)
    (hcover:D.T = A.biUnion part) (hdis: (A:Set κ).PairwiseDisjoint part)
    (hc: ∀ z ∈ A,CommonChart D (part z) (c z))
    {f q:Jets F} (hf:f ≠ 0) (hq:q ≠ 0) (hrel:IsRelPrime f q)
    {u:ℕ} (hqbox:InBox (shape4 q) bank) (hr:OnAll D u q) :
    1920 * u * mass D D.T f ≤ ∑ z ∈ A,B_A (c z) (ch (shape4 f)) bank:=by
  unfold mass
  rw [hcover,Finset.sum_biUnion hdis,Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hsub:part z ⊆ D.T:=by
    rw [hcover]
    exact fun _ hi => Finset.mem_biUnion.mpr ⟨z,hz,hi⟩
  exact price_of_companion D hpair hsub (hc z hz) hf hq hrel hqbox
    (fun i hi => hr i (hsub hi))

private theorem top_factor {L:Jets F} (hn:L ≠ 0) (ht:0 < (shape4 L).t) :
    ∃ g:Jets F,Irreducible g ∧ 0 < (shape4 g).t ∧ g ∣ L:=by
  induction L using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ u hu =>
    obtain ⟨v,hv⟩:=hu.exists_right_inv
    have hv0:v ≠ 0:=fun hz => by simp [hz] at hv
    have h:= (shape4_mul_eq hn hv0).2.2
    rw [hv] at h
    have hz: (shape4 (1:Jets F)).t = 0:=MvPolynomial.degreeOf_one 3
    omega
  | h₃ a p ha hp ih =>
    by_cases h:0 < (shape4 p).t
    · exact ⟨p,hp.irreducible,h,dvd_mul_right _ _⟩
    have he:= (shape4_mul_eq hp.ne_zero ha).2.2
    obtain ⟨g,hg,hgpos,hgd⟩:=ih ha (by omega)
    exact ⟨g,hg,hgpos,hgd.trans (dvd_mul_left _ _)⟩

def lowerBox (s:Shape):Shape:= ⟨s.b+1,s.j+1,1⟩

/-- A linear lift with nonvanishing last partial at the incident primes suffices.
Its content may have arbitrary factors. Only one primitive factor is used for
all the primes, both as chart and as companion. -/
theorem lower_price (hpair:MixedPairs D) {f L:Jets F}
    (hf:f ≠ 0) (ht: (shape4 f).t = 0)
    (hL: (shape4 L).t = 1) (hb:InBox (shape4 L) (lowerBox (shape4 f)))
    (hinc: ∀ i ∈ D.T,f ∈ D.P i → L ∈ D.P i ∧ pderiv 3 L ∉ D.P i) :
    1920 * mass D D.T f ≤
      B_A (chart (lowerBox (shape4 f))) (ch (shape4 f)) (clip (lowerBox (shape4 f))):=by
  have hn:L ≠ 0:=fun hz => by simp [hz,shape4] at hL
  obtain ⟨g,hg,hgt,q,hq⟩:=top_factor hn (by omega)
  have hq0:q ≠ 0:=fun hz => hn (by rw [hq,hz,mul_zero])
  have he:=shape4_mul_eq hg.ne_zero hq0
  rw [← hq] at he
  have hgt1: (shape4 g).t = 1:=by omega
  have hgb:InBox (shape4 g) (lowerBox (shape4 f)):=by
    unfold InBox at hb ⊢
    omega
  have hq3:q.degreeOf 3 = 0:=by
    change (shape4 q).t = 0
    omega
  have hdiv:q ∣ pderiv 3 L:=by
    rw [hq,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hq3,mul_zero,add_zero]
    exact dvd_mul_left _ _
  have hsub:through D f ⊆ D.T:=fun _ hi => ((mem_through D).mp hi).1
  have hmem: ∀ i ∈ through D f,g ∈ D.P i:=by
    intro i hi
    obtain ⟨hl,hs⟩:=hinc i (hsub hi) ((mem_through D).mp hi).2
    rw [hq] at hl
    exact ((D.prime i (hsub hi)).mem_or_mem hl).resolve_right
      (fun h => hs ((D.P i).mem_of_dvd hdiv h))
  have hc:CommonChart D (through D f) (chart (lowerBox (shape4 f))):=by
    refine ⟨le_max_right _ _,le_rfl,le_max_right _ _,g,hg,hgt,?_,
      ⟨hgb.1.trans (le_max_left _ _),hgb.2.1.trans (le_max_left _ _),hgb.2.2⟩,hmem⟩
    rw [hgt1]
    decide
  have hp:IsRelPrime g f:=by
    apply hg.isRelPrime_iff_not_dvd.mpr
    rintro ⟨a,ha⟩
    have ha0:a ≠ 0:=fun hz => hf (by rw [ha,hz,mul_zero])
    have h:= (shape4_mul_eq hg.ne_zero ha0).2.2
    rw [← ha] at h
    omega
  rw [← mass_through D f]
  refine price_of_companion D hpair hsub hc hf hg.ne_zero hp.symm hgb (r:=1) ?_
  intro i hi
  have _:=D.prime i (hsub hi)
  exact (Koala6977.HigherDetect.sym_one (P:=D.P i) (f:=g)).mpr (hmem i hi)

/-! ## Two transverse coordinates and the companion mass test -/

def supportSize:ℕ:=1911342284634230
def sourceMass:ℕ:=610669894942562097

def prefixMass (n:ℕ → ℕ) (k:ℕ):ℕ:= ∑ i ∈ range k,n (i+1)

/-- The pivot inequality is needed only up to the comparison index. -/
def Losses (n:ℕ → ℕ) (k:ℕ):Prop:=
  ∀ i:ℕ,i < k → (i+1) * (n (i+1) - n (i+2)) ≤ (i+2) * (n i - n (i+1))

-- The right subtraction is exact by antitonicity. Keep the products as
-- parameters so that the subtraction argument is purely additive.
private theorem add_of_loss {a b c d:ℕ} (h:a - b ≤ c - d) (hd:d ≤ c) :
    a + d ≤ c + b:=by
  omega

private theorem loss_sum {n:ℕ → ℕ} (hn:Antitone n) {k:ℕ}
    (hl:Losses n k) (i:ℕ) (hi:i ≤ k) :
    (i+2) * n i ≤ 2 * n 0 + i * n (i+1):=by
  induction i with
  | zero => simp
  | succ i ih =>
    have h:=hl i hi
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at h
    have hm: (i+2) * n (i+1) ≤ (i+2) * n i:=
      Nat.mul_le_mul_left (i+2) (hn (Nat.le_succ i))
    have hl' : (i+1) * n (i+1) + (i+2) * n (i+1) ≤
        (i+2) * n i + (i+1) * n (i+2):=add_of_loss h hm
    have hprev:=ih (Nat.le_of_succ_le hi)
    have hstep: (i+1+2) * n (i+1) + i * n (i+1) ≤
        2*n 0 + (i+1)*n (i+2) + i*n (i+1):=by
      calc
        _ = (i+1)*n (i+1) + (i+2)*n (i+1):=by ring
        _ ≤ (i+2)*n i + (i+1)*n (i+2):=hl'
        _ ≤ (2*n 0 + i*n (i+1)) + (i+1)*n (i+2):=Nat.add_le_add hprev le_rfl
        _ = _:=by ring
    exact Nat.le_of_add_le_add_right hstep

/-- No division is rounded in the prefix estimate. -/
theorem prefix_bound {n:ℕ → ℕ} (hn:Antitone n) {k:ℕ} (hl:Losses n k) :
    3 * prefixMass n k + (k+2) * n 0 ≤ 3 * k * n 0 + (k+2) * n k:=by
  suffices h: ∀ i ≤ k,3 * prefixMass n i + (i+2) * n 0 ≤
      3 * i * n 0 + (i+2) * n i from h k le_rfl
  intro i
  induction i with
  | zero => simp [prefixMass]
  | succ i ih =>
    intro hi
    have he:prefixMass n (i+1) = prefixMass n i + n (i+1):=by
      unfold prefixMass
      rw [Finset.sum_range_succ]
    rw [he]
    have hprev:=ih (by omega)
    have hs:=loss_sum hn hl i (by omega)
    calc
      _ = (3*prefixMass n i + (i+2)*n 0) + (3*n (i+1) + n 0):=by ring
      _ ≤ (3*i*n 0 + (i+2)*n i) + (3*n (i+1) + n 0):=Nat.add_le_add hprev le_rfl
      _ ≤ (3*i*n 0 + (2*n 0 + i*n (i+1))) + (3*n (i+1) + n 0):=
        Nat.add_le_add (Nat.add_le_add le_rfl hs) le_rfl
      _ = _:=by ring

private theorem prefix_mono (n:ℕ → ℕ):Monotone (prefixMass n):=by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- A supplied prefix mass determines which simultaneous orders are available. -/
theorem simultaneous_positive_at {n:ℕ → ℕ} (hn:Antitone n) (h0:n 0 = supportSize)
    {M r shift:ℕ} (horder:3*r*supportSize < 3*(M-shift*supportSize)+(r+2)*supportSize)
    (hl:Losses n r) (hs: ∃ t,M - shift * supportSize ≤ prefixMass n t) :
    0 < n r:=by
  obtain ⟨t,ht⟩:=hs
  by_contra hnpos
  have hz:n r ≤ 0:=le_of_not_gt hnpos
  have hnil: ∀ i ≥ r,n i = 0:=fun _ hi => Nat.eq_zero_of_le_zero ((hn hi).trans hz)
  have hflat: ∀ a,prefixMass n (r+a) = prefixMass n r:=by
    intro a
    induction a with
    | zero => rfl
    | succ a ih =>
      change prefixMass n (r+a+1) = prefixMass n r
      unfold prefixMass at ih ⊢
      rw [Finset.sum_range_succ,hnil _ (by omega),add_zero]
      exact ih
  have h:=ht.trans (prefix_mono n (Nat.le_add_left t r))
  rw [hflat] at h
  have hcap:=prefix_bound hn hl
  rw [h0,hnil r le_rfl] at hcap
  omega

/-- The two choices of simultaneous order in allocation 01. -/
theorem simultaneous_positive {n:ℕ → ℕ} (hn:Antitone n) (h0:n 0 = supportSize)
    {r shift:ℕ} (hcase: (r = 475 ∧ shift = 3) ∨ (r = 465 ∧ shift = 10))
    (hl:Losses n r) (hs: ∃ t,sourceMass - shift * supportSize ≤ prefixMass n t) :
    0 < n r:=by
  apply simultaneous_positive_at hn h0 ?_ hl hs
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

/-- For a common divisor of weight at least m, the surviving box at i has
total plus five times index at most 101760 - m * (i + 1 - u).
The extra 34 comes from the four unit-cube shifts in §6. -/
def tailCoord (m u i:ℕ):ℕ:=101794 - (i+1-u) * m

def quarticDen:ℕ:=2 * 131^3

def quartic (m u i:ℕ):ℕ:=84 * tailCoord m u i ^ 4 / quarticDen

def tailBound (m u i:ℕ):ℕ:=84 * tailCoord m u i ^ 5 / (5*m*quarticDen)

private theorem fifth_step (m u i:ℕ) (hi:u ≤ i+1) :
    5*m * tailCoord m u (i+1) ^ 4 + tailCoord m u (i+1) ^ 5 ≤
      tailCoord m u i ^ 5:=by
  by_cases hz:tailCoord m u (i+1) = 0
  · simp [hz]
  have he:tailCoord m u i = tailCoord m u (i+1) + m:=by
    unfold tailCoord at hz ⊢
    rw [show i+1+1-u = (i+1-u)+1 by omega,Nat.succ_mul] at hz ⊢
    omega
  rw [he]
  set y:=tailCoord m u (i+1)
  calc
    _ ≤ (5*m*y^4 + y^5) + (10*m^2*y^3 + 10*m^3*y^2 + 5*m^4*y + m^5):=
      Nat.le_add_right _ _
    _ = (y+m)^5:=by ring

/-- An integral majorant obtained by finite differences. This is deliberately
a little weaker than summing the individual floors. It suffices for both cases. -/
theorem quartic_tail {n:ℕ → ℕ} {m u k:ℕ} (hm:0 < m) (hk:u ≤ k)
    (hvol: ∀ i ≥ k,quarticDen * n i ≤ 84 * tailCoord m u i ^ 4) (a:ℕ) :
    prefixMass n (k+a) ≤ prefixMass n k + tailBound m u k:=by
  let C₀:=5*m*quarticDen
  have hC:0 < C₀:=by unfold C₀ quarticDen; positivity
  have hstep (i:ℕ) (hi:k ≤ i) :
      C₀ * n (i+1) + 84 * tailCoord m u (i+1) ^ 5 ≤ 84 * tailCoord m u i ^ 5:=by
    change 5*m*quarticDen * n (i+1) + _ ≤ _
    rw [mul_assoc (5*m)]
    calc
      _ ≤ 5*m * (84 * tailCoord m u (i+1) ^ 4) + 84 * tailCoord m u (i+1) ^ 5:=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hvol (i+1) (by omega))) le_rfl
      _ = 84 * (5*m * tailCoord m u (i+1) ^ 4 + tailCoord m u (i+1) ^ 5):=by ring
      _ ≤ _:=Nat.mul_le_mul_left 84 (fifth_step m u i (by omega))
  have htel:C₀ * prefixMass n (k+a) + 84 * tailCoord m u (k+a) ^ 5 ≤
      C₀ * prefixMass n k + 84 * tailCoord m u k ^ 5:=by
    induction a with
    | zero => exact le_rfl
    | succ a ih =>
      change C₀ * prefixMass n (k+a+1) + 84 * tailCoord m u (k+a+1) ^ 5 ≤ _
      have he:prefixMass n (k+a+1) = prefixMass n (k+a) + n (k+a+1):=by
        unfold prefixMass
        rw [Finset.sum_range_succ]
      rw [he,mul_add]
      have h:=hstep (k+a) (by omega)
      omega
  have hd:prefixMass n (k+a) - prefixMass n k ≤ tailBound m u k:=by
    apply (Nat.le_div_iff_mul_le hC).mpr
    rw [mul_comm,Nat.mul_sub_left_distrib]
    omega
  omega

/-- A small integer test for the contradiction after prefix and tail comparison. -/
def Certified (m u k:ℕ):Prop:=
  0 < m ∧ u ≤ k ∧
  3*k*supportSize + (k+2)*quartic m u k + 3*tailBound m u k <
    3*(sourceMass - 3*supportSize) + (k+2)*supportSize

theorem full_cert:Certified 356 326 423:=by unfold Certified; decide
theorem divided_cert:Certified 260 275 389:=by unfold Certified; decide

theorem incompatible_volume {n:ℕ → ℕ} {m u k:ℕ} (hc:Certified m u k)
    (hn:Antitone n) (h0:n 0 = supportSize) (hl:Losses n k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass n t)
    (hvol: ∀ i ≥ k,quarticDen * n i ≤ 84 * tailCoord m u i ^ 4):False:=by
  obtain ⟨t,ht⟩:=hs
  obtain ⟨hm,hk,htest⟩:=hc
  have hpre:=prefix_bound hn hl
  rw [h0] at hpre
  have hcap:n k ≤ quartic m u k:=by
    apply (Nat.le_div_iff_mul_le (show 0 < quarticDen by decide)).mpr
    rw [mul_comm]
    exact hvol k le_rfl
  have hh:=Nat.mul_le_mul_left (k+2) hcap
  have ht' := (ht.trans (prefix_mono n (Nat.le_add_left t k))).trans
    (quartic_tail hm hk hvol t)
  omega

/-! ## Actual spaces on a downward closed four-jet support -/

abbrev Columns:=Finset (Fin 4 →₀ ℕ)

def Down (J:Columns):Prop:= ∀ x ∈ J,∀ y,y ≤ x → y ∈ J
def BankColumns (J:Columns):Prop:= ∀ x ∈ J,x ∈ Box4Support 32160 13920 4320

def layer (J:Columns) (r:ℕ):Submodule F (Jets F) where
  carrier:= { f | f ∈ restrictSupport F (J:Set (Fin 4 →₀ ℕ)) ∧ OnAll D r f }
  zero_mem' :=by
    refine ⟨Submodule.zero_mem _,?_⟩
    intro i hi
    have _:=D.prime i hi
    unfold MemSymbolicPower
    rw [map_zero]
    exact Ideal.zero_mem _
  add_mem' :=by
    intro f g hf hg
    refine ⟨Submodule.add_mem _ hf.1 hg.1,?_⟩
    intro i hi
    have _:=D.prime i hi
    unfold MemSymbolicPower
    rw [map_add]
    exact Ideal.add_mem _ (hf.2 i hi) (hg.2 i hi)
  smul_mem' :=by
    intro c f hf
    refine ⟨Submodule.smul_mem _ c hf.1,?_⟩
    intro i hi
    have _:=D.prime i hi
    unfold MemSymbolicPower
    rw [MvPolynomial.smul_eq_C_mul,map_mul]
    exact Ideal.mul_mem_left _ _ (hf.2 i hi)

def ranks (J:Columns) (r:ℕ):ℕ:=Module.finrank F (layer D J r)

variable {J:Columns}

theorem mem_layer {r:ℕ} {f:Jets F} :
    f ∈ layer D J r ↔ f.support ⊆ J ∧ OnAll D r f:=by
  change f ∈ restrictSupport F (J:Set (Fin 4 →₀ ℕ)) ∧ OnAll D r f ↔ _
  simp only [MvPolynomial.mem_restrictSupport_iff,Set.subset_def,Finset.subset_iff,
    Finset.mem_coe]

private theorem support_box (hJ:BankColumns J) {f:Jets F} (h:f.support ⊆ J) :
    f ∈ Box4Submodule F 32160 13920 4320:=by
  rw [Box4Submodule,mem_restrictSupport_iff]
  exact fun x hx => hJ x (h hx)

theorem layer_box (hJ:BankColumns J) (r:ℕ) :
    layer D J r ≤ Box4Submodule F 32160 13920 4320:=
  fun _ hf => support_box hJ ((mem_layer D).mp hf).1

theorem layer_anti (J:Columns):Antitone (layer D J):=by
  intro a b hab f hf
  obtain ⟨h,hm⟩:= (mem_layer D).mp hf
  exact (mem_layer D).mpr ⟨h,onAll_mono D hm hab⟩

theorem layer_finite (J:Columns) (r:ℕ):Module.Finite F (layer D J r):=by
  have _:Module.Finite F (restrictSupport F (J:Set (Fin 4 →₀ ℕ))):=
    MvPolynomial.restrictSupport_finite J.finite_toSet
  exact Submodule.finiteDimensional_of_le
    (show layer D J r ≤ restrictSupport F (J:Set (Fin 4 →₀ ℕ)) from fun _ hf => hf.1)

theorem ranks_anti (J:Columns):Antitone (ranks D J):=by
  intro a b hab
  have _:=layer_finite D J a
  exact Submodule.finrank_mono (layer_anti D J hab)

theorem ranks_zero (J:Columns):ranks D J 0 = J.card:=by
  have he:layer D J 0 = restrictSupport F (J:Set (Fin 4 →₀ ℕ)):=by
    refine le_antisymm (fun _ h => h.1) ?_
    intro f hf
    refine ⟨hf,?_⟩
    intro i hi
    have _:=D.prime i hi
    simp [MemSymbolicPower,Ideal.one_eq_top]
  rw [ranks,he,MvPolynomial.finrank_restrictSupport_finset]

/-- Transfer the contact filtration to the full simultaneous-order spaces.
Only the first shift layers can be lost. Use shift 3 on retained primes, or
shift 10 when the principal early factors are imposed as well. -/
theorem supply_from_rows_at {M:ℕ} (hcard:J.card = supportSize) (U:ℕ → Submodule F (Jets F))
    (shift:ℕ) (hU: ∀ i,∀ W ∈ U i,W.support ⊆ J ∧ OnAll D (i-shift) W)
    (hs: ∃ t,M ≤ prefixMass (fun i => Module.finrank F (U i)) t) :
    ∃ t,M - shift*supportSize ≤ prefixMass (ranks D J) t:=by
  obtain ⟨t,ht⟩:=hs
  have hdim (i:ℕ):Module.finrank F (U i) ≤ ranks D J (i-shift):=by
    have _:=layer_finite D J (i-shift)
    exact Submodule.finrank_mono (show U i ≤ layer D J (i-shift) from
      fun W hw => (mem_layer D).mpr (hU i W hw))
  have hfront: (∑ i ∈ range shift,Module.finrank F (U (i+1))) ≤ shift*supportSize:=by
    calc
      _ ≤ ∑ _i ∈ range shift,supportSize:=by
        refine Finset.sum_le_sum fun i _ => ?_
        exact ((hdim (i+1)).trans (ranks_anti D J (Nat.zero_le _))).trans
          (le_of_eq ((ranks_zero D J).trans hcard))
      _ = _:=by simp
  have hrest: (∑ i ∈ range t,Module.finrank F (U (shift+i+1))) ≤
      prefixMass (ranks D J) t:=by
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [show shift+i+1-shift = i+1 by omega] using hdim (shift+i+1)
  have h:=ht.trans (prefix_mono _ (Nat.le_add_left t shift))
  unfold prefixMass at h
  rw [Finset.sum_range_add] at h
  have htotal:M ≤ shift*supportSize + prefixMass (ranks D J) t:=
    h.trans (Nat.add_le_add hfront hrest)
  have htail:=Nat.sub_le_sub_right htotal (shift*supportSize)
  rw [Nat.add_sub_cancel_left] at htail
  exact ⟨t,htail⟩

theorem supply_from_rows (hcard:J.card = supportSize) (U:ℕ → Submodule F (Jets F))
    (shift:ℕ) (hU: ∀ i,∀ W ∈ U i,W.support ⊆ J ∧ OnAll D (i-shift) W)
    (hs: ∃ t,sourceMass ≤ prefixMass (fun i => Module.finrank F (U i)) t) :
    ∃ t,sourceMass - shift*supportSize ≤ prefixMass (ranks D J) t:=
  supply_from_rows_at D hcard U shift hU hs

theorem layer_deriv (hd:Down J) {r:ℕ} {f:Jets F}
    (h:f ∈ layer D J (r+1)) (j:Fin 4):pderiv j f ∈ layer D J r:=by
  obtain ⟨hs,hm⟩:= (mem_layer D).mp h
  refine (mem_layer D).mpr ⟨?_,onAll_deriv D j hm⟩
  intro x hx
  have hx' :x + Finsupp.single j 1 ∈ f.support:=by
    rw [mem_support_iff,coeff_pderiv] at hx
    rw [mem_support_iff]
    exact fun hz => hx (by rw [hz,zero_mul])
  exact hd _ (hs hx') _ le_self_add

/-- The public smooth/singular alternatives imply exactly the rank loss needed
here. The call uses only the support and height conditions, with no hit count. -/
theorem losses_of_prime_cases [CharP F K1.p] [Infinite F]
    (hd:Down J) (hb:BankColumns J)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    {k:ℕ} (hk:k < 766):Losses (ranks D J) k:=by
  have _: ∀ i,Module.Finite F (layer D J i):=layer_finite D J
  have hdeg: ∀ f:Jets F,f.support ⊆ J → f.totalDegree ≤ 32160:=
    fun _ hf => (mem_box4Submodule_iff.mp (support_box hb hf)).1
  have hc:=Koala6977.HigherDetect.curved_of_cases_on (p:=K1.p)
    D.T D.P D.prime J hd hdeg (layer D J) (fun _ _ => mem_layer D)
    hht hpc (by decide)
  intro i hi
  have h:=hc (i+1) (by omega) (by omega)
  change ((i+1:ℕ):ℤ) * ((ranks D J (i+1):ℤ) - (ranks D J (i+2):ℤ)) ≤
    (((i+1:ℕ):ℤ)+1) * ((ranks D J i:ℤ) - (ranks D J (i+1):ℤ)) at h
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul,
    Int.natCast_sub (ranks_anti D J (Nat.le_succ (i+1))),
    Int.natCast_sub (ranks_anti D J (Nat.le_succ i))]
  rw [show ((i+2:ℕ):ℤ) = ((i+1:ℕ):ℤ)+1 by omega]
  exact h

theorem simultaneous_equation_at (hb:BankColumns J) (hcard:J.card = supportSize)
    {M r shift:ℕ} (horder:3*r*supportSize < 3*(M-shift*supportSize)+(r+2)*supportSize)
    (hl:Losses (ranks D J) r)
    (hs: ∃ t,M - shift * supportSize ≤ prefixMass (ranks D J) t) :
    ∃ W:Jets F,W ≠ 0 ∧ InBox (shape4 W) bank ∧ OnAll D r W:=by
  have hp:=simultaneous_positive_at (ranks_anti D J) ((ranks_zero D J).trans hcard) horder hl hs
  have hn: ∃ W ∈ layer D J r,W ≠ 0:=by
    by_contra! h
    have hbot:layer D J r = ⊥ :=eq_bot_iff.mpr h
    rw [ranks,hbot,finrank_bot] at hp
    omega
  obtain ⟨W,hw,hnw⟩:=hn
  exact ⟨W,hnw,mem_box4Submodule_iff.mp (layer_box D hb r hw),((mem_layer D).mp hw).2⟩

theorem simultaneous_equation (hb:BankColumns J) (hcard:J.card = supportSize)
    {r shift:ℕ} (hcase: (r = 475 ∧ shift = 3) ∨ (r = 465 ∧ shift = 10))
    (hl:Losses (ranks D J) r)
    (hs: ∃ t,sourceMass - shift * supportSize ≤ prefixMass (ranks D J) t) :
    ∃ W:Jets F,W ≠ 0 ∧ InBox (shape4 W) bank ∧ OnAll D r W:=by
  apply simultaneous_equation_at D hb hcard ?_ hl hs
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

private theorem iterate_in_layer (hd:Down J) (j:Fin 4) {u a:ℕ} {W:Jets F}
    (hW:W ∈ layer D J (u+a)): (pderiv j)^[a] W ∈ layer D J u:=by
  induction a generalizing W with
  | zero => exact hW
  | succ a ih =>
    rw [Function.iterate_succ_apply]
    exact ih (layer_deriv D hd hW j)

private theorem exact_below {f W:Jets F} {a:ℕ} (h: ¬ f ^ a ∣ W) :
    ∃ b < a,∃ R:Jets F,W = f ^ b * R ∧ ¬ f ∣ R:=by
  induction a with
  | zero => exact (h (by rw [pow_zero]; exact one_dvd _)).elim
  | succ a ih =>
    by_cases ha:f ^ a ∣ W
    · obtain ⟨R,hR⟩:=ha
      refine ⟨a,Nat.lt_succ_self _,R,hR,?_⟩
      rintro ⟨z,hz⟩
      exact h ⟨z,by rw [hR,hz,pow_succ,mul_assoc]⟩
    · obtain ⟨b,hb,hR⟩:=ih ha
      exact ⟨b,Nat.lt_succ_of_lt hb,hR⟩

private theorem some_proper_partial [CharP F K1.p] {f:Jets F} (hf:Irreducible f)
    (hp:f.totalDegree < K1.p): ∃ j:Fin 4,¬ f ∣ pderiv j f:=by
  have hs:f.vars.Nonempty:=by
    by_contra! he
    have heq:=vars_eq_empty_iff_eq_C.mp he
    have hn:f.coeff 0 ≠ 0:=fun hz => hf.ne_zero (by rw [heq,hz,map_zero])
    apply hf.not_isUnit
    rw [heq]
    exact (isUnit_iff_ne_zero.mpr hn).map C
  obtain ⟨j,hj⟩:=hs
  exact ⟨j,proper_partial hf.ne_zero j
    (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hj))
    ((degreeOf_le_totalDegree f j).trans_lt hp)⟩

/-- Common divisibility propagates to powers even for lower factors and for
indices far beyond the characteristic. Only the *actual* exponent in a nonzero
row is used in the exact derivative. -/
theorem forced_power [CharP F K1.p] (hd:Down J) (hb:BankColumns J)
    {f:Jets F} (hf:Irreducible f) (hp:f.totalDegree < K1.p)
    {u:ℕ} (hcommon: ∀ W ∈ layer D J u,f ∣ W)
    (i:ℕ) (W:Jets F) (hw:W ∈ layer D J i):f ^ (i+1-u) ∣ W:=by
  by_contra h
  obtain ⟨b,hb',R,he,hR⟩:=exact_below h
  have hr:R ≠ 0:=fun hz => hR (by rw [hz]; exact dvd_zero _)
  have hbound:= (mem_box4Submodule_iff.mp (layer_box D hb i hw)).1
  have hdeg:= (shape4_mul_eq (pow_ne_zero b hf.ne_zero) hr).1
  rw [← he,(shape_pow hf.ne_zero b).1] at hdeg
  have hge:1 ≤ (shape4 f).b:=one_le_totalDegree_of_irreducible hf
  have hmul:=Nat.mul_le_mul_left b hge
  have hbp:b < K1.p:=by
    have:32160 < K1.p:=by decide
    omega
  obtain ⟨j,hj⟩:=some_proper_partial hf hp
  have hlow:W ∈ layer D J (u+b):=layer_anti D J (by omega:u+b ≤ i) hw
  rw [he] at hlow
  exact exact_partial hf j hj hbp hR (hcommon _ (iterate_in_layer D hd j hlow))

/-- Plain rectangular counting input from §6. This can be supplied by a
lattice count, independently of the primes, the layer number and the divisor. -/
def BoxVolume (F:Type*) [Field F]:Prop:=
  ∀ x ≤ 32160,∀ y ≤ 13920,∀ V:Submodule F (Jets F),V ≤ Box4Submodule F x y 4320 →
    quarticDen * Module.finrank F V ≤ 84 * (x + 5*y + 34)^4

def weight (f:Jets F):ℕ:= (shape4 f).b + 5 * (shape4 f).j

/-- The volume input only applies to *undivided* rectangles. A nonzero
quotient is used to check the subtractions before invoking that input. -/
theorem volume_after_division (hv:BoxVolume F)
    {V:Submodule F (Jets F)} (hV:V ≤ Box4Submodule F 32160 13920 4320)
    {f:Jets F} (hf:f ≠ 0) {m a:ℕ} (hm:m ≤ weight f)
    (hd: ∀ W ∈ V,f ^ a ∣ W) :
    quarticDen * Module.finrank F V ≤ 84 * (101794 - a * m)^4:=by
  have ha:=pow_ne_zero a hf
  by_cases hz:V = ⊥
  · rw [hz,finrank_bot,mul_zero]
    exact Nat.zero_le _
  have hn: ∃ W ∈ V,W ≠ 0:=by
    by_contra! he
    exact hz (eq_bot_iff.mpr he)
  obtain ⟨W,hw,hw0⟩:=hn
  obtain ⟨R,he⟩:=hd W hw
  have hr:R ≠ 0:=fun h => hw0 (by rw [he,h,mul_zero])
  have hbox:=mem_box4Submodule_iff.mp (hV hw)
  have hsum:=shape4_mul_eq ha hr
  rw [← he] at hsum
  let x:=32160 - (shape4 (f ^ a)).b
  let y:=13920 - (shape4 (f ^ a)).j
  have hxy:x + 5*y + 34 ≤ 101794 - a*m:=by
    have hle:=Nat.mul_le_mul_left a hm
    unfold weight at hle
    rw [Nat.mul_add,mul_left_comm a 5] at hle
    have heq:=shape_pow hf a
    unfold x y
    omega
  have hquot:quotientSubmodule V (f ^ a) ≤ Box4Submodule F x y 4320:=by
    intro q hq
    have hmem:=mem_box4Submodule_iff.mp (quotientSubmodule_le_box4_sub hV ha hq)
    exact mem_box4Submodule_iff.mpr
      ⟨hmem.1,hmem.2.1,hmem.2.2.trans (Nat.sub_le _ _)⟩
  rw [← finrank_quotientSubmodule V ha hd]
  exact (hv x (Nat.sub_le _ _) y (Nat.sub_le _ _) _ hquot).trans
    (Nat.mul_le_mul_left 84 (Nat.pow_le_pow_left hxy 4))

theorem escape_large_factor [CharP F K1.p] (hv:BoxVolume F)
    (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    {m u k:ℕ} (hc:Certified m u k) (hl:Losses (ranks D J) k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    {f:Jets F} (hf:Irreducible f) (hp:f.totalDegree < K1.p) (hm:m ≤ weight f) :
    ∃ W ∈ layer D J u,¬ f ∣ W:=by
  by_contra! h
  apply incompatible_volume hc (ranks_anti D J) ((ranks_zero D J).trans hcard) hl hs
  intro i _
  exact volume_after_division hv (layer_box D hb i) hf.ne_zero hm
    (forced_power D hd hb hf hp h i)

open UniqueFactorizationMonoid

/-- Unlike the usual extraction with a global gcd condition, H need not belong
to V. Factors outside H may divide the entire subspace. -/
theorem avoid_product [Infinite F] {V:Submodule F (Jets F)} {H:Jets F}
    (hH:H ≠ 0) (hnu: ¬ IsUnit H)
    (havoid: ∀ f:Jets F,Irreducible f → f ∣ H → ∃ W ∈ V,¬ f ∣ W) :
    ∃ Q ∈ V,Q ≠ 0 ∧ IsRelPrime H Q:=by
  classical
  let _:StrongNormalizationMonoid (Jets F):=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let S:= (normalizedFactors H).toFinset
  let bad (f:Jets F):= ((Ideal.span {f}).restrictScalars F).comap V.subtype
  have hbad: ∀ f ∈ S,bad f ≠ ⊤ :=by
    intro f hmem htop
    have hm:f ∈ normalizedFactors H:=Multiset.mem_toFinset.mp hmem
    obtain ⟨W,hW,hn⟩:=havoid f (irreducible_of_normalized_factor f hm)
      (dvd_of_mem_normalizedFactors hm)
    have h: (⟨W,hW⟩:V) ∈ bad f:=by rw [htop]; trivial
    exact hn (Ideal.mem_span_singleton.mp h)
  obtain ⟨Q,hQ⟩:=exists_notMem_biUnion_proper_submodules_infinite S bad hbad
  have hcop:IsRelPrime H Q.val:=by
    apply isRelPrime_of_forall_normalizedFactors_not_dvd hH
    intro f hf hdiv
    exact hQ f (Multiset.mem_toFinset.mpr hf) (Ideal.mem_span_singleton.mpr hdiv)
  refine ⟨Q.val,Q.property,?_,hcop⟩
  intro hzero
  exact hnu (hcop (dvd_refl H) (by rw [hzero]; exact dvd_zero _))

/-- The one row Q is valid simultaneously at every retained prime, and
coprime to H with all multiplicities preserved. Use this for nonempty products. -/
theorem large_companion [CharP F K1.p] [Infinite F] (hv:BoxVolume F)
    (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    {m u k:ℕ} (hc:Certified m u k) (hl:Losses (ranks D J) k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    {H:Jets F} (hH:H ≠ 0) (hnu: ¬ IsUnit H) (hp:H.totalDegree < K1.p)
    (hlarge: ∀ f:Jets F,Irreducible f → f ∣ H → m ≤ weight f) :
    ∃ Q:Jets F,Q ≠ 0 ∧ IsRelPrime H Q ∧ InBox (shape4 Q) bank ∧ OnAll D u Q:=by
  have havoid: ∀ f:Jets F,Irreducible f → f ∣ H → ∃ W ∈ layer D J u,¬ f ∣ W:=by
    intro f hf hdiv
    exact escape_large_factor D hv hd hb hcard hc hl hs hf
      ((totalDegree_le_of_dvd_of_isDomain hdiv hH).trans_lt hp) (hlarge f hf hdiv)
  obtain ⟨Q,hQ,hQ0,hcop⟩:=avoid_product hH hnu havoid
  exact ⟨Q,hQ0,hcop,mem_box4Submodule_iff.mp (layer_box D hb u hQ),
    ((mem_layer D).mp hQ).2⟩

/-! ## Discrete volume certificate

First increase the total bound to at least the index bound, after clipping
index to three times total. Write d for the excess total. Repeated summation
in variables of index 1, 2 and 3 gives polynomial majorants. The constant 84
in place of the continuous optimum 81 pays for the increase of the total.
-/

section Counting

private def strip (d y:ℕ):ℕ:=
  ∑ b ∈ range (y+1),(d + (y-b) + 1)

private def slices (d y:ℕ):ℕ:=
  ∑ c ∈ range (y/2+1),strip (d+c) (y-2*c)

private def blocks (d y:ℕ):ℕ:=
  ∑ t ∈ range (y/3+1),slices (d+2*t) (y-3*t)

private theorem strip_eq (d y:ℕ):2 * strip d y = (y+1)*(2*d+y+2):=by
  induction y with
  | zero => simp [strip]; ring
  | succ y ih =>
    have he:strip d (y+1) = strip d y + (d+(y+1)+1):=by
      unfold strip
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
    rw [he,mul_add,ih]
    ring

private theorem slices_step (d y:ℕ) :
    slices d (y+2) = slices (d+1) y + strip d (y+2):=by
  unfold slices
  rw [show (y+2)/2 = y/2+1 by omega,Finset.sum_range_succ']
  simp only [Nat.add_zero,Nat.mul_zero,Nat.sub_zero]
  refine congrArg (fun n => n + strip d (y+2)) (Finset.sum_congr rfl ?_)
  intro i _
  rw [show d + (i+1) = d+1+i by omega,show y+2-2*(i+1) = y-2*i by omega]

private theorem blocks_step (d y:ℕ) :
    blocks d (y+3) = blocks (d+2) y + slices d (y+3):=by
  unfold blocks
  rw [show (y+3)/3 = y/3+1 by omega,Finset.sum_range_succ']
  simp only [Nat.add_zero,Nat.mul_zero,Nat.sub_zero]
  refine congrArg (fun n => n + slices d (y+3)) (Finset.sum_congr rfl ?_)
  intro i _
  rw [show d + 2*(i+1) = d+2+2*i by omega,show y+3-3*(i+1) = y-3*i by omega]

private def p₂ (d y:ℕ):= (y+3)^2*(2*d+y+3)
private def p₃ (d y:ℕ):= (y+6)^3*(24*d+13*y+30)

private theorem slices_bound (d y:ℕ):8 * slices d y ≤ p₂ d y:=by
  induction y using Nat.strong_induction_on generalizing d with
  | ind y ih =>
    by_cases hy:y < 2
    · have he:slices d y = strip d y:=by
        simp [slices,show y/2 = 0 by omega]
      rw [he,show 8 * strip d y = 4 * (2 * strip d y) by ring,strip_eq]
      unfold p₂
      interval_cases y <;> ring_nf <;> omega
    obtain ⟨z,hz⟩: ∃ z,y = z+2:= ⟨y-2,by omega⟩
    subst y
    rw [slices_step,mul_add,show 8 * strip d (z+2) = 4 * (2 * strip d (z+2)) by ring,
      strip_eq]
    refine (Nat.add_le_add (ih z (by omega) (d+1)) le_rfl).trans ?_
    calc
      _ ≤ p₂ (d+1) z + 4*((z+2+1)*(2*d+(z+2)+2)) + (32+8*z+8*d):=
        Nat.le_add_right _ _
      _ = p₂ d (z+2):=by unfold p₂; ring

private theorem blocks_bound (d y:ℕ):864 * blocks d y ≤ p₃ d y:=by
  induction y using Nat.strong_induction_on generalizing d with
  | ind y ih =>
    by_cases hy:y < 3
    · have he:blocks d y = slices d y:=by
        simp [blocks,show y/3 = 0 by omega]
      rw [he,show 864 * slices d y = 108 * (8 * slices d y) by ring]
      refine (Nat.mul_le_mul_left 108 (slices_bound d y)).trans ?_
      unfold p₂ p₃
      interval_cases y <;> ring_nf <;> omega
    obtain ⟨z,hz⟩: ∃ z,y = z+3:= ⟨y-3,by omega⟩
    subst y
    rw [blocks_step,mul_add,show 864 * slices d (z+3) = 108 * (8 * slices d (z+3)) by ring]
    refine (Nat.add_le_add (ih z (by omega) (d+2))
      (Nat.mul_le_mul_left 108 (slices_bound d (z+3)))).trans ?_
    calc
      _ ≤ p₃ (d+2) z + 108*p₂ d (z+3) +
          (10125 + 3348*z + 270*z^2 + 4536*d + 648*d*z):=Nat.le_add_right _ _
      _ = p₃ d (z+3):=by unfold p₂ p₃; ring

private theorem quartic_opt (t v:ℕ):t^3*(24*v) ≤ t^4 + 34992*v^4:=by
  apply Int.ofNat_le.mp
  push_cast
  have h:=mul_nonneg (sq_nonneg ((t:ℤ) - 18*(v:ℤ)))
    (show 0 ≤ (t:ℤ)^2 + 12*(t:ℤ)*(v:ℤ) + 108*(v:ℤ)^2 by positivity)
  calc
    _ ≤ (t:ℤ)^3 * (24*(v:ℤ)) + ((t:ℤ) - 18*(v:ℤ))^2 *
        ((t:ℤ)^2 + 12*(t:ℤ)*(v:ℤ) + 108*(v:ℤ)^2):=le_add_of_nonneg_right h
    _ = _:=by ring

private theorem p₃_bound (x y:ℕ) (h:y ≤ 3*x) :
    quarticDen * p₃ (x-y) y ≤ 864 * (84 * (x+5*y+34)^4):=by
  by_cases hy:y ≤ x
  · obtain ⟨d,hd⟩: ∃ d,x = d+y:= ⟨x-y,by omega⟩
    subst x
    rw [Nat.add_sub_cancel]
    have hc:=quartic_opt (131*(y+6)) (d+y+5*y+34)
    have hh:quarticDen * p₃ d y ≤ 864 * (81 * (d+y+5*y+34)^4):=by
      let t:=131*(y+6)
      let v:=d+y+5*y+34
      have h' :quarticDen * p₃ d y + 2*t^4 ≤ 864*(81*v^4) + 2*t^4:=by
        calc
          _ = 2 * (t^3*(24*v)):=by unfold t v quarticDen p₃; ring
          _ ≤ 2 * (t^4 + 34992*v^4):=Nat.mul_le_mul_left _ hc
          _ = _:=by ring
      exact Nat.le_of_add_le_add_right h'
    exact hh.trans (Nat.mul_le_mul_left 864 (Nat.mul_le_mul_right _ (by decide:81 ≤ 84)))
  · rw [Nat.sub_eq_zero_of_le (by omega:x ≤ y)]
    have hv:=Nat.pow_le_pow_left (show 16*(y+6) ≤ 3*(x+5*y+34) by omega) 4
    rw [mul_pow,mul_pow] at hv
    have h₁:p₃ 0 y ≤ 13 * (y+6)^4:=by
      unfold p₃
      calc
        _ ≤ (y+6)^3 * (13*(y+6)):=Nat.mul_le_mul_left _ (by omega)
        _ = _:=by ring
    -- 892 lies between 13 * quarticDen / 16^4 and 864 * 84 / 3^4.
    calc
      _ ≤ quarticDen * (13 * (y+6)^4):=Nat.mul_le_mul_left _ h₁
      _ = (quarticDen * 13) * (y+6)^4:= (Nat.mul_assoc _ _ _).symm
      _ ≤ (892 * 16^4) * (y+6)^4:=
        Nat.mul_le_mul_right _ (by decide:quarticDen * 13 ≤ 892 * 16^4)
      _ = 892 * (16^4 * (y+6)^4):=Nat.mul_assoc _ _ _
      _ ≤ 892 * (3^4 * (x+5*y+34)^4):=Nat.mul_le_mul_left _ hv
      _ = (892 * 3^4) * (x+5*y+34)^4:= (Nat.mul_assoc _ _ _).symm
      _ ≤ (864 * 84) * (x+5*y+34)^4:=
        Nat.mul_le_mul_right _ (by decide:892 * 3^4 ≤ 864 * 84)
      _ = _:=Nat.mul_assoc _ _ _

/-- The image enumerates a relaxation. Multiplicities in the image can only
lower its cardinality, so no injectivity argument is needed. -/
private def enlarged (d y:ℕ):Columns:=
  ((range (y/3+1)).sigma fun t =>
    (range ((y-3*t)/2+1)).sigma fun c =>
      (range (y-3*t-2*c+1)).sigma fun b =>
        range (d+2*t+c+(y-3*t-2*c-b)+1)).image fun e =>
          Finsupp.single (0:Fin 4) e.2.2.2 + Finsupp.single (1:Fin 4) e.2.2.1 +
            Finsupp.single (2:Fin 4) e.2.1 + Finsupp.single (3:Fin 4) e.1

private theorem enlarged_card (d y:ℕ): (enlarged d y).card ≤ blocks d y:=by
  unfold enlarged
  refine Finset.card_image_le.trans ?_
  simp [Finset.card_sigma,Finset.card_range,blocks,slices,strip]

private theorem enlarged_contains (x y:ℕ) :
    Box4Support x y 4320 ⊆
      (enlarged (x - min y (3*x)) (min y (3*x)):Set (Fin 4 →₀ ℕ)):=by
  intro m hm
  change m ∈ enlarged (x - min y (3*x)) (min y (3*x))
  unfold enlarged
  have hb:=hm.1
  have hj:=hm.2.1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at hb
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp),Fin.sum_univ_four] at hj
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two] at hj
  refine Finset.mem_image.mpr ⟨⟨m 3,⟨m 2,⟨m 1,m 0⟩⟩⟩,?_,?_⟩
  · simp only [Finset.mem_sigma,Finset.mem_range]
    omega
  · ext i
    fin_cases i <;> simp [Finsupp.add_apply]

theorem box_volume (F:Type*) [Field F]:BoxVolume F:=by
  intro x _ y _ V hV
  let z:=min y (3*x)
  let E:=enlarged (x-z) z
  have he:V ≤ MvPolynomial.restrictSupport F (E:Set (Fin 4 →₀ ℕ)):=
    hV.trans (MvPolynomial.restrictSupport_mono F (enlarged_contains x y))
  have _:Module.Finite F (MvPolynomial.restrictSupport F (E:Set (Fin 4 →₀ ℕ))):=
    MvPolynomial.restrictSupport_finite E.finite_toSet
  have hc:Module.finrank F V ≤ blocks (x-z) z:=
    (Submodule.finrank_mono he).trans
      ((le_of_eq (MvPolynomial.finrank_restrictSupport_finset (K:=F) E)).trans
        (enlarged_card (x-z) z))
  have hu:= (Nat.mul_le_mul_left 864 hc).trans (blocks_bound (x-z) z)
  have h:= (Nat.mul_le_mul_left quarticDen hu).trans (p₃_bound x z (min_le_right _ _))
  rw [mul_left_comm quarticDen 864] at h
  have h' :=Nat.le_of_mul_le_mul_left h (by decide:0 < 864)
  exact h'.trans (Nat.mul_le_mul_left 84
    (Nat.pow_le_pow_left (by unfold z; omega) 4))

end Counting

/-! ## Summing the retained orders -/

/-- Local orders add on nonzero products at the smooth native generic points. -/
def AdditiveOrders:Prop:=
  ∀ i ∈ D.T,∀ f g:Jets F,f ≠ 0 → g ≠ 0 → D.v i (f*g) = D.v i f + D.v i g

theorem mass_unit {H:Jets F} (hu:IsUnit H):mass D D.T H = 0:=by
  unfold mass
  apply Finset.sum_eq_zero
  intro i hi
  have hn:H ∉ D.P i:=fun h =>
    (D.prime i hi).ne_top ((D.P i).eq_top_of_isUnit_mem h hu)
  rw [D.outside i hi H hn,zero_mul]

theorem mass_mul (ha:AdditiveOrders D) {f g:Jets F} (hf:f ≠ 0) (hg:g ≠ 0) :
    mass D D.T (f*g) = mass D D.T f + mass D D.T g:=by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [ha i hi f g hf hg,add_mul]

theorem mass_prod {τ:Type*} (ha:AdditiveOrders D) (A:Finset τ) (f:τ → Jets F)
    (hn: (∏ z ∈ A,f z) ≠ 0) :
    mass D D.T (∏ z ∈ A,f z) = ∑ z ∈ A,mass D D.T (f z):=by
  classical
  induction A using Finset.induction with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact mass_unit D isUnit_one
  | insert z A hz ih =>
    rw [Finset.prod_insert hz] at hn ⊢
    have h₁:=left_ne_zero_of_mul hn
    have h₂:=right_ne_zero_of_mul hn
    rw [mass_mul D ha h₁ h₂,ih h₂,Finset.sum_insert hz]

/-- Numerical comparison for one small factor and the algebraic witnesses that
make the comparison applicable. Neither alternative contains a surface price
as a premise. The integer cost is measured in units of 1/(1920 u). -/
def DirectInput (u:ℕ) (f:Jets F) (cost:ℕ):Prop:=
  (∀ i ∈ D.T,f ∉ D.P i) ∨
  ((shape4 f).t = 0 ∧
    (∃ L:Jets F,(shape4 L).t = 1 ∧ InBox (shape4 L) (lowerBox (shape4 f)) ∧
      ∀ i ∈ D.T,f ∈ D.P i → L ∈ D.P i ∧ pderiv 3 L ∉ D.P i) ∧
    u * B_A (chart (lowerBox (shape4 f))) (ch (shape4 f)) (clip (lowerBox (shape4 f))) ≤ cost)
  ∨
  (Irreducible f ∧ 0 < (shape4 f).t ∧ (shape4 f).t < K1.p ∧
    ∃ (W E:Jets F) (a e l:ℕ),10 < e ∧ a+e ≤ l ∧ InBox (shape4 W) bank ∧
      OnAll D (l-3) W ∧ f ^ a ∣ W ∧ ¬ f ^ (a+1) ∣ W ∧ IsRelPrime f E ∧
      (∀ i ∈ D.T,E ∉ D.P i) ∧ E ^ (e-10) ∣ W ∧
      u * B_A (chart (shape4 f)) (ch (shape4 f)) (clip (residual (shape4 E) (e-10))) ≤
        (e-3)*cost)

theorem direct_price [CharP F K1.p] (hpair:MixedPairs D) {u cost:ℕ} {f:Jets F}
    (hf:f ≠ 0) (h:DirectInput D u f cost):1920*u * mass D D.T f ≤ cost:=by
  rcases h with hout | ⟨ht,⟨L,hL,hb,hi⟩,hcost⟩ |
    ⟨hir,ht,hp,W,E,a,e,l,he,hl,hb,hm,hfa,hn,hr,hE,hd,hcost⟩
  · have hz:mass D D.T f = 0:=by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [D.outside i hi f (hout i hi),zero_mul]
    rw [hz,mul_zero]
    exact Nat.zero_le _
  · rw [mul_comm 1920 u,mul_assoc]
    exact (Nat.mul_le_mul_left u (lower_price D hpair hf ht hL hb hi)).trans hcost
  · have hcut:=derivative_price D hpair hir ht hp he hl hb hm hfa hn hr hE hd
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < e-3 by omega)
    rw [show (e-3) * (1920*u * mass D D.T f) =
        u * (1920*(e-3) * mass D D.T f) by ring]
    exact (Nat.mul_le_mul_left u hcut).trans hcost

def Mode (m u k:ℕ):Prop:=
  Certified m u k ∧ k < 766

/-- Price of the whole large product, including the empty product. The input
on rank losses is discharged from the local prime alternatives here. -/
theorem large_price [CharP F K1.p] [Infinite F] [DecidableEq ι] {κ:Type*}
    (hpair:MixedPairs D) (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    {m u k:ℕ} (mode:Mode m u k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    (A:Finset κ) (part:κ → Finset ι) (c:κ → Shape)
    (hcover:D.T = A.biUnion part) (hdis: (A:Set κ).PairwiseDisjoint part)
    (hc: ∀ z ∈ A,CommonChart D (part z) (c z))
    {H:Jets F} (hH:H ≠ 0) (hp:H.totalDegree < K1.p)
    (hlarge: ∀ f:Jets F,Irreducible f → f ∣ H → m ≤ weight f) :
    1920*u * mass D D.T H ≤ ∑ z ∈ A,B_A (c z) (ch (shape4 H)) bank:=by
  by_cases hunit:IsUnit H
  · rw [mass_unit D hunit,mul_zero]
    exact Nat.zero_le _
  have hnum:Certified m u k ∧ k < 766:=mode
  have hl:=losses_of_prime_cases D hd hb hht hpc hnum.2
  obtain ⟨Q,hQ,hcop,hbox,horder⟩:=
    large_companion D (box_volume F) hd hb hcard hnum.1 hl hs hH hunit hp hlarge
  exact price_on_charts D hpair A part c hcover hdis hc hH hQ hcop hbox horder

/-- End-to-end order accounting for a factored simultaneous equation.
Small factors are indexed by occurrence. H includes all large multiplicities.
No disjointness between small and large incidences is required. -/
theorem retained_price [CharP F K1.p] [Infinite F] [DecidableEq ι] {κ τ:Type*}
    (hpair:MixedPairs D) (ha:AdditiveOrders D)
    (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    {m u k r:ℕ} (mode:Mode m u k)
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t)
    (A:Finset κ) (part:κ → Finset ι) (c:κ → Shape)
    (hcover:D.T = A.biUnion part) (hdis: (A:Set κ).PairwiseDisjoint part)
    (hc: ∀ z ∈ A,CommonChart D (part z) (c z))
    (H:Jets F) (B:Finset τ) (f:τ → Jets F) (cost:τ → ℕ)
    (hne:H * (∏ z ∈ B,f z) ≠ 0)
    (hbox:InBox (shape4 (H * (∏ z ∈ B,f z))) bank)
    (hord:OnAll D r (H * (∏ z ∈ B,f z)))
    (hlarge: ∀ g:Jets F,Irreducible g → g ∣ H → m ≤ weight g)
    (hsmall: ∀ z ∈ B,DirectInput D u (f z) (cost z)) :
    1920 * u * r * (∑ i ∈ D.T,D.w i) ≤
      (∑ z ∈ A,B_A (c z) (ch (shape4 H)) bank) + ∑ z ∈ B,cost z:=by
  have hH:=left_ne_zero_of_mul hne
  have hB:=right_ne_zero_of_mul hne
  have hp:H.totalDegree < K1.p:=by
    have hdeg: (H * (∏ z ∈ B,f z)).totalDegree ≤ 32160:=hbox.1
    exact ((totalDegree_le_of_dvd_of_isDomain (dvd_mul_right _ _) hne).trans hdeg).trans_lt
      (by decide)
  have hbig:=large_price D hpair hd hb hcard hht hpc mode hs
    A part c hcover hdis hc hH hp hlarge
  have hsum:r * (∑ i ∈ D.T,D.w i) ≤ mass D D.T (H * (∏ z ∈ B,f z)):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (D.order i hi r _ hne (hord i hi))
  rw [mul_assoc (1920*u) r]
  refine (Nat.mul_le_mul_left _ hsum).trans ?_
  rw [mass_mul D ha hH hB,mass_prod D ha B f hB,mul_add,Finset.mul_sum]
  exact Nat.add_le_add hbig (Finset.sum_le_sum fun z hz =>
    direct_price D hpair (Finset.prod_ne_zero_iff.mp hB z hz) (hsmall z hz))

/-! ## A common equation before assignment to charts -/

section Frobenius
open Koala6978.Jet4.AlgGeo

private theorem coord_weight {p:ℕ} [Fact p.Prime] [CharP F p] {τ:Type*}
    (b:Module.Basis τ F (FrobSpace F p 1)) (j:τ) (z:Fin 4 → Fin (p^1))
    (W:Jets F) (hn:frobCoord p 1 b j z W ≠ 0) (w:Fin 4 → ℕ) :
    p * (frobCoord p 1 b j z W).weightedTotalDegree w ≤ W.weightedTotalDegree w:=by
  classical
  have hs: (frobCoord p 1 b j z W).support.Nonempty:=by
    by_contra h
    exact hn (support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨m,hm,he⟩:=Finset.exists_mem_eq_sup _ hs (fun e => Finsupp.weight w e)
  have hm' :p^1 • m + remToFinsupp z ∈ W.support:=by
    by_contra h
    have hz:=MvPolynomial.notMem_support_iff.mp h
    rw [MvPolynomial.mem_support_iff,coeff_frobCoord,hz,
      show (⟨0⟩:FrobSpace F p 1) = 0 from rfl,map_zero,Finsupp.zero_apply] at hm
    exact hm rfl
  have hle:=MvPolynomial.le_weightedTotalDegree w hm'
  rw [map_add] at hle
  have hfirst:Finsupp.weight w (p^1 • m) ≤ W.weightedTotalDegree w:=
    (Nat.le_add_right _ _).trans hle
  rw [map_nsmul,pow_one,smul_eq_mul] at hfirst
  rw [MvPolynomial.weightedTotalDegree,he]
  exact hfirst

def blockBox (s:Shape) (a:ℕ):Shape:=
  ⟨a*s.b / K1.p,a*s.j / K1.p,a*s.t / K1.p⟩

private theorem onAll_pow {r:ℕ} {W:Jets F} (hw:OnAll D r W) (a:ℕ) :
    OnAll D (r*a) (W ^ a):=by
  intro i hi
  have _:=D.prime i hi
  have h:=hw i hi
  unfold MemSymbolicPower at h ⊢
  rw [map_pow,pow_mul]
  exact Ideal.pow_mem_pow h a

private theorem frobenius_bot_le {R:Type*} [CommRing R] {q:ℕ} (hq:q ≠ 0) :
    frobeniusIdeal (⊥ :Ideal R) q ≤ ⊥ :=by
  unfold frobeniusIdeal
  apply Ideal.span_le.mpr
  rintro y ⟨x,hx,hy⟩
  change y ∈ (⊥ :Ideal R)
  apply Ideal.mem_bot.mpr
  rw [hy,Ideal.mem_bot.mp hx,zero_pow hq]

-- Keep the characteristic symbolic throughout reconstruction. In particular,
-- no polynomial or ideal power needs to reduce at the numerical value of p.
private theorem exists_common_coord {p:ℕ} [Fact p.Prime] [CharP F p]
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    {U:Jets F} (hn:U ≠ 0) (hu:OnAll D (2*p) U) :
    ∃ G:Jets F,G ≠ 0 ∧
      (∀ w:Fin 4 → ℕ,p * G.weightedTotalDegree w ≤ U.weightedTotalDegree w) ∧
      ∀ i ∈ D.T,G ∈ D.P i:=by
  classical
  let b:=Module.Basis.ofVectorSpace F (FrobSpace F p 1)
  have hpow:OnAll D (2 * p^1) U:=by simpa only [pow_one] using hu
  have hmem (i:ι) (hi:i ∈ D.T):U ∈ frobeniusIdeal (D.P i) (p ^ 1):=by
    have _:=D.prime i hi
    have ht: (D.P i).height ≤ (↑(2:ℕ):ℕ∞):=by simpa using (hht i hi).le
    exact mem_frobeniusIdeal_of_mem_maximalIdeal_pow p 1
      (P:=D.P i) (h:=2) (f:=U) (by decide) ht (hpow i hi)
  have hbot:frobeniusIdeal (⊥ :Ideal (Jets F)) (p ^ 1) ≤ ⊥ :=
    frobenius_bot_le (pow_ne_zero 1 (Fact.out:p.Prime).ne_zero)
  by_contra hnone
  apply hn
  apply Ideal.mem_bot.mp
  refine hbot ?_
  apply mem_frobeniusIdeal_of_forall_frobCoord_mem p 1 b
  intro j z
  rw [Ideal.mem_bot]
  by_contra hG
  exact hnone ⟨frobCoord p 1 b j z U,hG,coord_weight b j z U hG,
    fun i hi => frobCoord_mem_of_mem_frobeniusIdeal p 1 b j z (D.P i) (hmem i hi)⟩

/-- Extract one block over the possibly imperfect coefficient field. The chosen
coordinate works simultaneously at every prime. -/
theorem common_block [CharP F K1.p] (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    {r a:ℕ} (ha:2*K1.p ≤ r*a) {W:Jets F} (hn:W ≠ 0) (hw:OnAll D r W)
    {s:Shape} (hb:InBox (shape4 W) s) :
    ∃ G:Jets F,G ≠ 0 ∧ InBox (shape4 G) (blockBox s a) ∧ ∀ i ∈ D.T,G ∈ D.P i:=by
  have _:Fact (Nat.Prime K1.p):= ⟨k1_p_prime⟩
  have hpower:=onAll_mono D (onAll_pow D hw a) ha
  obtain ⟨G,hG,hc,hmem⟩:=
    exists_common_coord D (p:=K1.p) hht (pow_ne_zero a hn) hpower
  refine ⟨G,hG,?_,hmem⟩
  have hd:=shape_pow hn a
  have hscale {g t x:ℕ} (h:K1.p*g ≤ t) (ht:t = a*x)
      {y:ℕ} (hle:x ≤ y):g ≤ a*y / K1.p:=by
    apply (Nat.le_div_iff_mul_le k1_p_prime.pos).mpr
    rw [mul_comm]
    exact h.trans (ht.le.trans (Nat.mul_le_mul_left _ hle))
  unfold InBox blockBox
  refine ⟨hscale ?_ hd.1 hb.1,hscale ?_ hd.2.1 hb.2.1,hscale ?_ hd.2.2 hb.2.2⟩
  · rw [shape4_b_eq,shape4_b_eq]
    exact hc _
  · exact hc _
  · rw [shape4_t_eq,shape4_t_eq]
    exact hc _

theorem full_block_box:blockBox bank 8971396 = ⟨135,58,18⟩:=by rfl

theorem divided_block_box :
    blockBox (residual ⟨2,4,1⟩ 465) 9164329 = ⟨134,51,16⟩:=by rfl

/-- The full method uses the available mass and the block power for that order. -/
theorem full_equation_and_block_at [CharP F K1.p] [Infinite F]
    (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    {M r a:ℕ} (hr:r < 766) (ha:2*K1.p ≤ r*a)
    (horder:3*r*supportSize < 3*(M-3*supportSize)+(r+2)*supportSize)
    (hs: ∃ t,M - 3*supportSize ≤ prefixMass (ranks D J) t) :
    ∃ W G:Jets F,W ≠ 0 ∧ InBox (shape4 W) bank ∧ OnAll D r W ∧
      G ≠ 0 ∧ InBox (shape4 G) (blockBox bank a) ∧ ∀ i ∈ D.T,G ∈ D.P i:=by
  have hl:=losses_of_prime_cases D hd hb hht hpc hr
  obtain ⟨W,hn,hbox,hw⟩:=simultaneous_equation_at D hb hcard horder hl hs
  obtain ⟨G,hg,hgb,hm⟩:=common_block D hht ha hn hw hbox
  exact ⟨W,G,hn,hbox,hw,hg,hgb,hm⟩

/-- The full method needs no principal early conditions. -/
theorem full_equation_and_block [CharP F K1.p] [Infinite F]
    (hd:Down J) (hb:BankColumns J) (hcard:J.card = supportSize)
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    (hpc: ∀ i (hi:i ∈ D.T),@Koala6977.HigherDetect.PrimeCases F _ (D.P i) (D.prime i hi))
    (hs: ∃ t,sourceMass - 3*supportSize ≤ prefixMass (ranks D J) t) :
    ∃ W G:Jets F,W ≠ 0 ∧ InBox (shape4 W) bank ∧ OnAll D 475 W ∧
      G ≠ 0 ∧ InBox (shape4 G) ⟨135,58,18⟩ ∧ ∀ i ∈ D.T,G ∈ D.P i:=by
  simpa only [full_block_box] using full_equation_and_block_at D hd hb hcard hht hpc
    (r:=475) (a:=8971396) (by decide) (by decide) (by decide) hs

/-- Extract the divided block using the lower bound on the actual early shape. -/
theorem divided_equation_and_block_at [CharP F K1.p]
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    {W E:Jets F} {r a:ℕ} {cut:Shape} (ha:2*K1.p ≤ r*a)
    (hn:W ≠ 0) (hbox:InBox (shape4 W) bank) (hw:OnAll D r W)
    (hshape:InBox cut (shape4 E)) (hd:E ^ r ∣ W)
    (he: ∀ i ∈ D.T,E ∉ D.P i) :
    ∃ R G:Jets F,W = E ^ r * R ∧ R ≠ 0 ∧
      InBox (shape4 R) (residual (shape4 E) r) ∧ OnAll D r R ∧
      G ≠ 0 ∧ InBox (shape4 G) (blockBox (residual cut r) a) ∧ ∀ i ∈ D.T,G ∈ D.P i:=by
  obtain ⟨R,hr⟩:=hd
  have hrn:R ≠ 0:=fun hz => hn (by rw [hr,hz,mul_zero])
  have hr0:r ≠ 0:=by
    intro heq
    rw [heq,zero_mul] at ha
    exact (Nat.not_le_of_lt (by decide:0 < 2*K1.p)) ha
  have hen:E ≠ 0:=fun hz => hn (by rw [hr,hz,zero_pow hr0,zero_mul])
  have hdeg:=shape4_mul_eq (pow_ne_zero r hen) hrn
  rw [← hr] at hdeg
  have hp:=shape_pow hen r
  have hb:InBox (shape4 R) (residual (shape4 E) r):=by
    simp only [InBox,bank,residual] at hbox ⊢
    omega
  have hcut:InBox (shape4 R) (residual cut r):=
    ⟨hb.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left r hshape.1) _),
      hb.2.1.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left r hshape.2.1) _),
      hb.2.2.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left r hshape.2.2) _)⟩
  have hR:=onAll_cancel D he (show OnAll D r (E ^ r * R) by rwa [← hr])
  obtain ⟨G,hg,hgb,hm⟩:=common_block D hht ha hrn hR hcut
  exact ⟨R,G,hr,hrn,hb,hR,hg,hgb,hm⟩

/-- The divided method uses an equation with the extra principal orders. -/
theorem divided_equation_and_block [CharP F K1.p]
    (hht: ∀ i ∈ D.T,(D.P i).height = 2)
    {W E:Jets F} (hn:W ≠ 0) (hbox:InBox (shape4 W) bank) (hw:OnAll D 465 W)
    (hshape:InBox ⟨2,4,1⟩ (shape4 E)) (hd:E ^ 465 ∣ W)
    (he: ∀ i ∈ D.T,E ∉ D.P i) :
    ∃ R G:Jets F,W = E ^ 465 * R ∧ R ≠ 0 ∧
      InBox (shape4 R) (residual (shape4 E) 465) ∧ OnAll D 465 R ∧
      G ≠ 0 ∧ InBox (shape4 G) ⟨134,51,16⟩ ∧ ∀ i ∈ D.T,G ∈ D.P i:=by
  simpa only [divided_block_box] using divided_equation_and_block_at D hht
    (a:=9164329) (by decide) hn hbox hw hshape hd he

end Frobenius

end


end Koala6979.Part41
