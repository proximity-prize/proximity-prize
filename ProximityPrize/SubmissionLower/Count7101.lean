import ProximityPrize.SubmissionLower.Ridge7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- UpperSelect7101 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third7101
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a : ℕ}
variable {h : Form Generic 3}
namespace UpperSelect7101
abbrev J := Fin (3+1)
def expense (c b f j : ℕ) := if 4≤j then f else if 3≤j then c else b
variable {c b f k : ℕ}
theorem pos (hc : f ≤ c) (hf : 0 < f) (hb : 0 < b) (j : ℕ) : 0 < expense c b f j := by
  unfold expense;split_ifs <;> omega
theorem choose (hc : f ≤ c) (hf : 0 < f) (hb : 0 < b)
    (T : Finset (J → Generic)) (hn : b*b*c*f < T.card) :
    ∃ P : Ideal Forms, Nonempty (Concentrated (expense c b f (dim P)) T P) := by
  let p : ℕ → ℚ := fun i => allowance (expense c b f) i
  have hpos (i : ℕ) : 0 < p i := by
    unfold p
    exact_mod_cast allowance_pos _ (pos hc hf hb) i
  have hs : p (Nat.card J) < (T.card : ℚ) := by
    rw [show Nat.card J = 4 by simp [J]]
    unfold p
    exact_mod_cast (show allowance (expense c b f) 4 < T.card by simpa [allowance,expense] using hn)
  obtain ⟨P,hcl⟩ := select_profile (b:=p) (T:=T) (by simp [p,allowance]) hpos hs
  refine ⟨P,⟨p,hpos,?_,hcl⟩⟩
  change (allowance (expense c b f) (dim P - 1) : ℚ) * expense c b f (dim P) ≤ allowance (expense c b f) (dim P)
  suffices hh : allowance (expense c b f) (dim P - 1) * expense c b f (dim P) =
      allowance (expense c b f) (dim P) by exact_mod_cast hh.le
  conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
end UpperSelect7101
end Koala73.Slices.Orbit
end
end

/- PowerStep71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Power7101
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third7101
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a n l b : ℕ}
variable {f h : Forms}
def missed (g : Decoders) (t : Finset K) (h : Forms) :=
  t.filter fun z => eval (strand 3 g z) h ≠ 0
def Maximal (g : Decoders) (t : Finset K) (l : ℕ) (h : Forms) :=
  ∀ v, Prime v → Filtration.common (strand 3 g '' (t:Set K)) 3300 8082 (l+1) v → v ∣ h
end Koala73.Slices.Orbit.Power7101
end
end

noncomputable section
namespace Koala73.Slices.Orbit.LakeCount7101
open Koala73.Protocol
abbrev pts (g : Decoders) (t : Finset K) := strand 3 g '' (t:Set K)
end Koala73.Slices.Orbit.LakeCount7101
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
abbrev Quad := MvPolynomial (Fin 4) (Polynomial K)
abbrev J := Fin 3
abbrev Series := MvPolynomial J (Polynomial K)
variable {f : Quad} {b w : ℕ}
def drop (i : Fin 4) : J := if h : i.val < 3 then ⟨i.val,h⟩ else 0
def shrink : Quad →ₐ[Polynomial K] Series := rename drop
theorem shrink_weight (hw : WeightCap Fin.val w f) : WeightCap Fin.val w (shrink f) := by
  apply hw.substitute shrink.toRingHom
  · intro c
    change WeightCap Fin.val 0 (rename drop (C c))
    rw [rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename drop (MvPolynomial.X i))
  rw [rename_X]
  exact (WeightCap.var (w:=Fin.val) _).mono (by fin_cases i <;> decide)
theorem shrink_degree (h : f.totalDegree ≤ b) : (shrink f).totalDegree ≤ b :=
  (totalDegree_rename_le _ _).trans h
theorem stay (h : (3 : Fin 4) ∉ f.vars) (j : Fin 4) (hj : j ∈ f.vars) :
    (drop j).castSucc = j := by
  have hh : j ≠ 3 := fun he => h (he ▸ hj)
  have hs : j.val < 3 := by fin_cases j <;> first | decide | contradiction
  exact Fin.ext (by simp [drop,hs])
theorem unshrink (h : (3 : Fin 4) ∉ f.vars) :
    rename Fin.castSucc (shrink f) = f := by
  rw [shrink,rename_rename]
  suffices (rename (Fin.castSucc ∘ drop)).toRingHom f = (RingHom.id Quad) f from this
  apply hom_congr_vars ?_ ?_ rfl
  · apply RingHom.ext;intro c;simp
  intro j hj _
  simp [stay h j hj]
theorem shrink_eval (h : (3 : Fin 4) ∉ f.vars) (g : Decoders) (z : K) :
    eval (MereRidge7101.jet g z) (shrink f) = eval (MereRidge7101.jet g z) f := by
  conv_rhs => rw [←unshrink h,eval_rename]
  rfl
end Koala73.Slices.Orbit.LakeCove7101
end
/- MereAux7101 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereAux7101
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third7101
open scoped Polynomial Classical
abbrev J := Fin (3+1)
abbrev At := J → Generic
variable {r : I → K} {g : Decoders} {t u : Finset K} {a n j B H : ℕ}
variable {W : MereRidge7101.Scale 3} {T : Finset At} {c : At} {P : Ideal Forms}
variable {q : Forms} {b : ℕ}
theorem fee (W : MereRidge7101.Scale 3) (hc : cap H B q) :
    WeightCap W.wt (W.base*B + W.rise*H) q := by
  intro e he
  have ht := Nat.mul_le_mul_left W.base (hc.1 e he)
  have hu := Nat.mul_le_mul_left W.rise (hc.2 e he)
  rw [Finsupp.weight_eq_sum,Finset.mul_sum] at ht hu
  rw [Finsupp.weight_eq_sum]
  refine le_trans ?_ (Nat.add_le_add ht hu)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [MereRidge7101.Scale.wt,smul_eq_mul]
  exact le_of_eq (by ring)
theorem force (hi : Concentrated (b:ℚ) T P) (hb : 0 < b)
    (hT : ∀ x ∈ T, project W.wt c x ∈ u.image (strand 3 g)) (hs : u ⊆ t)
    (hc : cap H B q) (hv : ∀ z ∈ t, q ∈ thick (strand 3 g z) (j+1))
    (hn : W.base*B + W.rise*H < b*(j+1)) :
    q ∈ downstairs W.wt c P := by
  change pull W.wt c q ∈ P
  apply hi.impose (by positivity) (Nat.succ_pos j)
  · intro x hx
    obtain ⟨z,hz,he⟩ := mem_image.mp (hT _ (mem_filter.mp hx).1)
    apply thick_pull
    rw [←he]
    exact hv z (hs hz)
  exact_mod_cast ((fee W hc).fee c).trans_lt hn
end Koala73.Slices.Orbit.MereAux7101
end
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 37000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereAux7101
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third7101
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e : ℕ}
variable {W : MereRidge7101.Scale 3} {T : Finset At} {c : At} {P : Ideal Forms}
variable {q f h : Forms}
theorem upper (hT : ∀ x ∈ T, project W.wt c x ∈ u.image (strand 3 g)) (hs : u ⊆ t)
    (hi : Concentrated (UpperSelect7101.expense b W.budget e (dim P) : ℚ) T P)
    (hlarge : 3 ≤ dim P)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hn : W.base*B + W.rise*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : W.base*8082 + W.rise*3300 < b*(l+1))
    (ho : ∀ v, Prime v → Filtration.common (strand 3 g '' (t:Set K)) 3300 8082 (l+1) v → v ∣ h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) : False := by
  let R := downstairs W.wt c P
  have hr : dim R = dim P := down_dim _ W.wpos _
  have hrate : e ≤ UpperSelect7101.expense b W.budget e (dim P) := by
    unfold UpperSelect7101.expense; split_ifs <;> omega
  have hq' : q ∈ R := force hi (he.trans_le hrate) hT (Subset.refl u) hc hv
    (hn.trans_le (Nat.mul_le_mul_right _ hrate))
  have h3 : dim P = 3 := by
    have hle := natDegree_affineHilbertPolynomial_le_of_mem hq hq'
    rw [show Nat.card J = 4 by simp [J]] at hle
    change dim R ≤ 4-1 at hle
    omega
  rw [show UpperSelect7101.expense b W.budget e (dim P) = b by simp [h3,UpperSelect7101.expense]] at hi
  have hprime : R.IsPrime := prime_down hi.prime
  obtain ⟨v,hv',hp⟩ := top_factor hprime hq hq' (by rw [hr,h3];simp)
  have hdiv : v ∣ h := by
    apply ho v hv'
    intro Q hcap hthick
    exact (hp _).mp (force hi (he.trans_le hb) hT hs hcap
      (fun z hz => hthick _ ⟨z,hz,rfl⟩) hl)
  have hmem : pull W.wt c h ∈ P := (hp _).mpr hdiv
  have hem : (1 : Forms) ∈ P := by
    have hb' := he.trans_le hb
    apply hi.impose (by positivity) (by decide : 0 < 1)
    · intro x hx
      obtain ⟨z,hz,he⟩ := mem_image.mp (hT x (mem_filter.mp hx).1)
      have hx' := mem_zeroLocus_iff.mp (mem_filter.mp hx).2 _ hmem
      rw [aeval_eq_eval,eval_pull,←he] at hx'
      exact (hout z hz hx').elim
    simp; positivity
  apply hi.prime.ne_top
  apply top_unique
  intro q _
  simpa using P.mul_mem_left q hem
end Koala73.Slices.Orbit.MereAux7101
end
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereCount7101
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third7101
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e n : ℕ}
variable {q f h : Forms}
def frame (n : ℕ) (hn : 27≤n) (hu : n≤300) : MereRidge7101.Scale 3 :=
  ⟨1,5,n-16,n-13,by decide,by omega,by omega,.inr (by omega),by omega,by omega,by decide⟩
def lower (n : ℕ) (hn : 27≤n) (hu : n≤300) : MereRidge7101.Scale 2 :=
  ⟨1,5,n,n+3,by decide,by omega,by omega,.inr (by omega),by omega,by omega,by decide⟩
theorem product (hn : 27≤n) (hu : n≤300) :
    ∏ i, (frame n hn hu).wt i = 1056 := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  rfl
theorem room (hn : 27≤n) (hu : n≤300)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hx : 227800*(n-13)*(227800*(n-13))*b*e < u.card * 1056) :
    (lower n hn hu).room u.card := by
  have h := Nat.mul_le_mul_left (227800*227800) hp
  unfold MereRidge7101.Scale.room
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp only [allowance,MereRidge7101.Scale.rate,lower,MereRidge7101.Scale.top, Nat.reduceAdd,ite_true,
    show ¬(1:ℕ)=3 by decide,show ¬(2:ℕ)=3 by decide,ite_false]
  change 1*(227800*(n+3))*(227800*(n+3))*(1+2*5+n+1) < u.card * 66
  nlinarith only [h,hx]
end Koala73.Slices.Orbit.MereCount7101
end
end

/- MereCount7101 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereCount7101
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third7101
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e n : ℕ}
variable {q f h : Forms}
open Power7101 (missed Maximal)
open LakeCount7101 (pts)
variable {U₀ : Finset K}
theorem weight_cap {k : ℕ} {W : MereRidge7101.Scale k} {p : MvPolynomial (Fin (k+1)) (Polynomial K)} {v q w : ℕ} (h : p.totalDegree ≤ q)
    (hw : ∀ e ∈ p.support, e.weight Fin.val ≤ w)
    (hc : W.base*q+W.rise*w ≤ v) :
    WeightCap W.wt v p := by
  intro e he
  have ht := Nat.mul_le_mul_left W.base ((MvPolynomial.le_totalDegree he).trans h)
  have hu := Nat.mul_le_mul_left W.rise (hw e he)
  rw [Finsupp.sum_fintype _ _ (by simp),Finset.mul_sum] at ht
  rw [Finsupp.weight_eq_sum,Finset.mul_sum] at hu
  rw [Finsupp.weight_eq_sum]
  refine le_trans ?_ ((Nat.add_le_add ht hu).trans hc)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [MereRidge7101.Scale.wt,smul_eq_mul]
  exact le_of_eq (by ring)
theorem glen_count (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hs : u ⊆ t) (ht : u ⊆ U₀)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hf : f ≠ 0) (hfc : cap C D f) (hfv : ∀ z ∈ u, eval (strand 3 g z) f = 0)
    (hw : D + 5*C ≤ n) (hn : 27≤n) (hu : n≤300)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hh : B+5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) (ho : Power7101.Maximal g U₀ l h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) :
    u.card * 1056 ≤ 227800*(n-13)*(227800*(n-13))*b*e := by
  by_contra! hx
  obtain ⟨p,hne,hsub,heq⟩ := descend_jet (Polynomial K) (RatFunc K) f hf
  have hv' : ∀ z ∈ u, eval (MereRidge7101.jet g z) p = 0 := fun z hz => heq _ (hfv z hz)
  have hdeg := (support_degree hsub).trans (degree_le hfc.1)
  have hwt : WeightCap Fin.val C p := fun i hi => hfc.2 i (hsub hi)
  by_cases hj : (3 : Fin 4) ∈ p.vars
  · let W := frame n hn hu
    have hsize : W.budget*W.budget*b*e < u.card * ∏ i, W.wt i := by
      rw [product]; exact hx
    obtain ⟨c,T,hcard,hT⟩ := full_fibres W.wpos W.wchar (u.image (strand 3 g))
    rw [card_image_of_injOn ((hg.toSprig7101.strand_inj 3).mono
      (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hcard
    rw [←hcard] at hsize
    obtain ⟨P,⟨hi⟩⟩ := UpperSelect7101.choose hb he
      (by change 0 < 227800*(n-13);omega : 0 < W.budget) T hsize
    by_cases hlarge : 3 ≤ dim P
    · exact MereAux7101.upper (W:=W) (l:=l) (b:=b) (h:=h) hT ht hi hlarge hq hc hv
        (by change 1*B+5*H<_ ;omega) he hb (by change 1*8082+5*3300<_ ;omega) ho hout
    rw [show UpperSelect7101.expense b W.budget e (dim P) = W.budget by
      unfold UpperSelect7101.expense;split_ifs <;> omega] at hi
    have hproj : ∀ x ∈ T, ∃ z ∈ u, project W.wt c x = MereRidge7101.atJet g z := by
      intro x hx
      obtain ⟨z,hz,he⟩ := mem_image.mp (hT x hx)
      exact ⟨z,hz,he.symm⟩
    let V : MereRidge7101.Cloud W g u := ⟨c,T,P,hi,hproj⟩
    exact MereRidge7101.glen_top_cut71 hg hs hd V (i:=3)
      (weight_cap hdeg hwt (by change 1*D+5*C≤16+(n-16); omega))
      (fun j _ => Nat.le_of_lt_succ j.isLt)
      (by change 2*(n-16)+5≤2*(n-13);omega) hv' hj
  have hz : LakeCove7101.shrink p = 0 := by
    apply MereRidge7101.glen_sparseOn hg hs hd (room hn hu hp hx)
      (by change 2*n+5 ≤ 2*(n+3);omega)
      (weight_cap (LakeCove7101.shrink_degree hdeg) (LakeCove7101.shrink_weight hwt)
        (by change 1*D+5*C≤1+n;omega))
    intro z hz
    exact (LakeCove7101.shrink_eval hj g z).trans (hv' z hz)
  apply hne
  rw [← LakeCove7101.unshrink hj,hz,map_zero]
theorem glen_step (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hn : 27≤n) (hu : n≤221)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*(n+1))
    (hb : n+1≤b) (hl : 24582 < b*(l+1)) (ho : Maximal g t l h)
    (hf : f ≠ 0) (hc : f.totalDegree + 5*weightedTotalDegree Fin.val f ≤ n) :
    (missed g t h).card * 1056 ≤
      (227800*(n-13))*(227800*(n-13))*b*(n+1) + (missed g (missed g t h) f).card * 1056 := by
  let u := missed g t h \ missed g (missed g t h) f
  have hs : u ⊆ t := sdiff_subset.trans (show missed g t h ⊆ t from filter_subset _ _)
  have hv : ∀ z ∈ u, eval (strand 3 g z) f = 0 := by
    intro z hz
    by_contra he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
  have hw : cap (weightedTotalDegree Fin.val f) f.totalDegree f :=
    ⟨WeightCap.of_total le_rfl,Loom.highest _ _⟩
  have hu' : n≤300 := by omega
  have hcnt := MereCount7101.glen_count (h:=h) (l:=l) (b:=b) (k:=0) (e:=n+1) (n:=n) hg hd hs hs hf hw
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hv z hz)) hf hw hv
    hc hn hu' hp (by omega) (by omega) hb hl ho
    (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).2)
  have hi : (missed g t h).card ≤ u.card + (missed g (missed g t h) f).card := by
    exact card_le_card_sdiff_add_card
  exact (Nat.mul_le_mul_right 1056 hi).trans (by rw [add_mul];exact Nat.add_le_add_right hcnt _)
theorem glen_flat (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hn : 27≤n) (hu : n≤221)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*(n+1))
    (hb : n+1≤b) (hl : 24582 < b*(l+1)) (ho : Maximal g t l h)
    (hf : f ≠ 0) (hc : f.totalDegree + 5*weightedTotalDegree Fin.val f ≤ n) :
    (missed g t h).card * 1056 ≤
      (227800*(n-13))*(227800*(n-13))*b*(n+1) + (missed g t f).card * 1056 := by
  let u := missed g t h \ missed g t f
  have hs : u ⊆ t := sdiff_subset.trans (filter_subset _ _)
  have hv : ∀ z ∈ u, eval (strand 3 g z) f = 0 := by
    intro z hz
    by_contra he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,he⟩)
  have hw : cap (weightedTotalDegree Fin.val f) f.totalDegree f :=
    ⟨WeightCap.of_total le_rfl,Loom.highest _ _⟩
  have hu' : n≤300 := by omega
  have hcnt := MereCount7101.glen_count (h:=h) (l:=l) (b:=b) (k:=0) (e:=n+1) (n:=n) hg hd hs hs hf hw
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hv z hz)) hf hw hv
    hc hn hu' hp (by omega) (by omega) hb hl ho
    (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).2)
  have hi : (missed g t h).card ≤ u.card + (missed g t f).card := by
    exact card_le_card_sdiff_add_card
  exact (Nat.mul_le_mul_right 1056 hi).trans (by rw [add_mul];exact Nat.add_le_add_right hcnt _)
theorem glen_short_end (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card) (hs : U₀ ⊆ t) (ho : Maximal g U₀ l h)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ x ∈ pts g U₀, q ∈ thick x (k+1))
    (hp : 16*(267*267*276) ≤ 251*251*b*e)
    (hh : B + 5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) :
    (missed g U₀ h).card * 1056 ≤ 227800*251*(227800*251)*b*e := by
  obtain ⟨f,hf,hfc,hfv⟩ := hg.toSprig7101.short_jet71 hd hm
  have ht : missed g U₀ h ⊆ U₀ := filter_subset _ _
  exact MereCount7101.glen_count (k:=k) (n:=264) hg (by omega) (ht.trans hs) ht hq hc
    (fun z hz => hv _ ⟨z,ht hz,rfl⟩) hf hfc
    (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,hs (ht hz),rfl⟩)
    (by decide) (by decide) (by decide) hp hh he hb hl ho (fun z hz => (mem_filter.mp hz).2)
end Koala73.Slices.Orbit.MereCount7101
end
end

