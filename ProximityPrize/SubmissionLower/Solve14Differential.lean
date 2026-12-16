import ProximityPrize.SubmissionLower.Solve14Middle
import ProximityPrize.SubmissionLower.Proof06

/-!
# Nonstable divisors and curve lengths on the native graph

Use a cleared additive derivation. Iteration through order n defines
an ideal. If a local quotient has length at most n, its relations
cannot all lie in that ideal at a nonstable prime. This applies to the
contracted pair even when the global pair has an improper component.
-/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset
open scoped Classical
open P1 (K I)
open K1_13 (Geom Row extend)
open K1_13_6 (GenericField)
open Koala6978.Jet4.AlgGeo (cycleWeight cycleLength)
open Part23 (Slices five)
open Proof04 (chartSlices)
variable {s:Scalar} {Δ Γ:Labels} {F:Row 4} {P J:Ideal Five} {n m:ℕ}
  {b j:ℕ} {hb:2 ≤ b} {hj:3 ≤ j}

abbrev Operator:=Five →+ Five
def Leibniz (D:Operator):= ∀ x y,D (x*y) = D x*y + x*D y
def Stable (D:Operator) (P:Ideal Five):= ∀ x ∈ P,D x ∈ P
variable {D:Operator}

/-- The ideal of elements vanishing under the first n differentiations
includes the zeroth derivative. -/
def along (D:Operator) (hd:Leibniz D) (P:Ideal Five):ℕ → Ideal Five
  | 0 => P
  | n+1 =>
    let Q:=along D hd P n
    { carrier:= {x | x ∈ Q ∧ D x ∈ Q}
      zero_mem' := ⟨Q.zero_mem,by rw [map_zero]; exact Q.zero_mem⟩
      add_mem' :=by
        intro x y hx hy
        exact ⟨Q.add_mem hx.1 hy.1,by rw [map_add]; exact Q.add_mem hx.2 hy.2⟩
      smul_mem' :=by
        intro a x hx
        refine ⟨Q.mul_mem_left a hx.1,?_⟩
        change D (a*x) ∈ Q
        rw [hd a x]
        exact Q.add_mem (Q.mul_mem_left _ hx.1) (Q.mul_mem_left _ hx.2) }

variable {hd:Leibniz D}
theorem along_step {x:Five}:x ∈ along D hd P (n+1) ↔
    x ∈ along D hd P n ∧ D x ∈ along D hd P n:=Iff.rfl

theorem stable_le (hd:Leibniz D) (st:Stable D J) (h:J ≤ P) (n:ℕ) :
    J ≤ along D hd P n:=by
  induction n with
  | zero => exact h
  | succ n ih => exact fun x hx => along_step.mpr ⟨ih hx,ih (st x hx)⟩

private theorem small_cast (hp:P.IsPrime)
    {m:ℕ} (hm:0 < m) (hlt:m < K1.p): (m:Five) ∉ P:=by
  letI:=hp
  let φ:K1.K →+* Five ⧸ P:= (Ideal.Quotient.mk P).comp
    (MvPolynomial.C.comp ((algebraMap (Polynomial Geom) GenericField).comp
      (Polynomial.C.comp K1_13.embed)))
  intro h
  have hz: (m:K1.K) = 0:=by
    apply φ.injective
    rw [map_natCast,map_zero]
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact hlt.not_ge (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff K1.K K1.p m).mp hz))

theorem diff_power (hd:Leibniz D) (x:Five) (n:ℕ) :
    D (x^(n+1)) = ((n+1:ℕ):Five) * D x * x^n:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x (n+1),hd (x^(n+1)) x,ih,pow_succ x n]
    push_cast
    ring

theorem escape_power (hp:P.IsPrime) (hd:Leibniz D) {x c:Five} (hx:x ∈ P)
    (hdx:D x ∉ P) (hc:c ∉ P) (hn:n < K1.p) {m:ℕ} (hle:n ≤ m) :
    c*x^n ∉ along D hd P m:=by
  induction m generalizing n c with
  | zero =>
    have hn0:n = 0:=by omega
    rw [hn0,pow_zero,mul_one]
    exact hc
  | succ m ih =>
    intro h
    rcases n with _ | n
    · exact ih hc hn (Nat.zero_le _) (along_step.mp h).1
    have he:D (c*x^(n+1)) = (D c*x + c*((n+1:ℕ):Five)*D x)*x^n:=by
      rw [hd c (x^(n+1)),diff_power hd x n,pow_succ x n]
      ring
    have h' := (along_step.mp h).2
    rw [he] at h'
    have hnz:D c*x + c*((n+1:ℕ):Five)*D x ∉ P:=by
      intro hmem
      have hunit:= (P.add_mem_iff_right (P.mul_mem_left (D c) hx)).mp hmem
      exact hp.mul_notMem (hp.mul_notMem hc (small_cast hp (Nat.succ_pos n) hn)) hdx hunit
    exact ih hnz (Nat.lt_of_succ_lt hn) (Nat.le_of_succ_le_succ hle) h'

private theorem clear_power_of_length {R:Type*} [CommRing R] [IsNoetherianRing R]
    (J P:Ideal R) [P.IsPrime] {m:ℕ} (hl:cycleLength J P = (m:ℕ∞))
    {x:R} (hx:x ∈ P): ∃ e ∉ P,e*x^m ∈ J:=by
  let L:=Localization.AtPrime P
  letI:IsNoetherianRing L:=IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  unfold cycleLength at hl
  have h:=Proof06.pow_le_of_length (J.map (algebraMap R L)) (n:=m) hl
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L J (x^m)).mp
  rw [map_pow]
  exact h (Ideal.pow_mem_pow ((IsLocalization.AtPrime.to_map_mem_maximal_iff L P x).mpr hx) m)

/-- The length test uses no comparison between point multiplicity and
the multiplicity at a generic surface. -/
theorem nonstable_length (V:Slices GenericField Five)
    (hp:J.IsMinimalPrime P) (hd:Leibniz D) (bad: ¬ Stable D P) (hn:n < K1.p)
    (vanish: ∀ y ∈ J,∃ c:Five,c ∉ P ∧ c*y ∈ along D hd P n) :
    n+1 ≤ cycleWeight J P:=by
  letI:=hp.isPrime
  let m:=cycleWeight J P
  have hf:= (Part23.prime_filtration V J ∅ (by simp)).1 P hp
  have he: (m:ℕ∞) = cycleLength J P:=by
    simp only [m,cycleWeight,dite_eq_left hp.isPrime]
    exact ENat.natCast_toNat hf
  by_contra! h
  have hmn:m ≤ n:=Nat.le_of_lt_succ h
  unfold Stable at bad
  push Not at bad
  obtain ⟨x,hx,hdx⟩:=bad
  obtain ⟨e,he',hem⟩:=clear_power_of_length J P (m:=m) he.symm hx
  obtain ⟨c,hc,hce⟩:=vanish _ hem
  rw [← mul_assoc] at hce
  exact escape_power hp.isPrime hd hx hdx (hp.isPrime.mul_notMem hc he')
    (hmn.trans_lt hn) hmn hce

/-- The recurrence allows the correction from differentiating the
clearing denominator at each step. -/
structure Prefix (F:Row 4) (V:Slices GenericField Five) (s:Scalar) (Δ:Labels) where
  D:Operator
  rule:Leibniz D
  tangent:Stable D (graph F)
  row:ℕ → Five
  next: ∀ i,∃ c:Five,D (row i) = row (i+1) + c*row i
  fits: ∀ i,row i ∈ V.space (133500+i)
  hit: ∀ i,∀ a ∈ Δ,row i ∈ point s a

namespace Prefix
variable {V:Slices GenericField Five} (A:Prefix F V s Δ)

def system (r:ℕ):Submodule GenericField Five:=
  Submodule.span GenericField {x | ∃ i ≤ r,A.row i = x}

theorem entry {i r:ℕ} (hi:i ≤ r):A.row i ∈ A.system r:=
  Submodule.subset_span ⟨i,hi,rfl⟩

theorem nested {p q:ℕ} (h:p ≤ q):A.system p ≤ A.system q:=by
  apply Submodule.span_le.mpr
  rintro y ⟨i,hi,rfl⟩
  exact A.entry (hi.trans h)

theorem fits_system (r:ℕ):A.system r ≤ V.space (133500+r):=by
  apply Submodule.span_le.mpr
  rintro y ⟨i,hi,rfl⟩
  exact V.mono (Nat.add_le_add_left hi _) (A.fits i)

theorem hits_system {a:K} (ha:a ∈ Δ) (r:ℕ):common (A.system r) (point s a):=by
  change A.system r ≤ (point s a).restrictScalars GenericField
  apply Submodule.span_le.mpr
  rintro y ⟨i,_,rfl⟩
  exact A.hit i a ha

theorem through {r i d:ℕ} (h:common (A.system r) P) (hi:i+d ≤ r) :
    A.row i ∈ along A.D A.rule P d:=by
  induction d generalizing i with
  | zero => exact h _ (A.entry hi)
  | succ d ih =>
    obtain ⟨c,hc⟩:=A.next i
    have h₁:=ih (i:=i) (by omega)
    have h₂:=ih (i:=i+1) (by omega)
    rw [along_step,hc]
    exact ⟨h₁,Ideal.add_mem _ h₂ (Ideal.mul_mem_left _ c h₁)⟩

theorem through_span {r p d:ℕ} (h:common (A.system r) P) (hp:p+d ≤ r) :
    common (A.system p) (along A.D A.rule P d):=by
  change A.system p ≤ (along A.D A.rule P d).restrictScalars GenericField
  apply Submodule.span_le.mpr
  rintro y ⟨i,hi,rfl⟩
  exact A.through (i:=i) h (by omega:i+d ≤ r)

theorem face_length (hp: (face F (A.row 0)).IsMinimalPrime P)
    (hc:common (A.system 5625) P) (bad: ¬ Stable A.D P) :
    5626 ≤ cycleWeight (face F (A.row 0)) P:=by
  suffices ∀ n:ℕ,n < K1.p → n ≤ 5625 → n+1 ≤ cycleWeight (face F (A.row 0)) P from
    this 5625 (by decide) le_rfl
  intro n hn hi
  have h:face F (A.row 0) ≤ along A.D A.rule P n:=
    sup_le (stable_le A.rule A.tangent (le_sup_left.trans hp.le) _)
      ((Ideal.span_singleton_le_iff_mem _).mpr (A.through (i:=0) (d:=n) hc (by omega)))
  refine nonstable_length (n:=n) V hp A.rule bad hn ?_
  exact fun y hy => ⟨1,hp.isPrime.one_notMem,by rw [one_mul]; exact h hy⟩

theorem curve_length {T:Labels} {a:K} {z:Five} (ha:a ∈ T) (hP:P ≤ point s a)
    (hz:z ∈ A.system 5625)
    (hp: (restricted s T F (A.row 0) z).IsMinimalPrime P)
    (openAt:openCoord F ∉ P)
    (hc:common (A.system 12525) P) (bad: ¬ Stable A.D P) :
    6901 ≤ cycleWeight (restricted s T F (A.row 0) z) P:=by
  have hr:raw F (A.row 0) ≤ P:=
    le_sup_left.trans ((le_atMarks T (pts s) (pairCut F (A.row 0) z)).trans hp.le)
  have hg:graph F ≤ P:=le_sup_left.trans (face_le hp.isPrime openAt hr)
  suffices ∀ n:ℕ,n < K1.p → 5625+n ≤ 12525 →
      n+1 ≤ cycleWeight (restricted s T F (A.row 0) z) P from
    this 6900 (by decide) (by decide)
  intro n hn hi
  have both:=A.through_span (p:=5625) (d:=n) hc hi
  have h:pairCut F (A.row 0) z ≤ along A.D A.rule P n:=
    sup_le ((raw_le _ _).trans (sup_le (stable_le A.rule A.tangent hg _)
      ((Ideal.span_singleton_le_iff_mem _).mpr (both _ (A.entry (Nat.zero_le _))))))
      ((Ideal.span_singleton_le_iff_mem _).mpr (both _ hz))
  refine nonstable_length (n:=n) V hp A.rule bad hn ?_
  intro y hy
  obtain ⟨d,hd,he⟩:=clear_restriction ha hy
  exact ⟨d,fun h => hd (hP h),h he⟩

theorem tests (B:Prefix F (chartSlices GenericField hb hj) s Δ) (r:ℕ) :
    Tests (chartSlices GenericField hb hj) s Δ (B.system r) (133500+r):=by
  refine ⟨fun x hx => ?_,fun x hx a ha => B.hits_system ha r x hx⟩
  exact five.shift_box (B.fits_system r hx) (133500+r) le_rfl

end Prefix
end
end Koala6979.Solve14
