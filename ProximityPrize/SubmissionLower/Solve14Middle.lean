import ProximityPrize.SubmissionLower.Solve14Residual
/-!
# The middle cut after removing common surfaces

Cut the first equation by a single short combination. The second
equation can be a zero divisor elsewhere. On the selected marks we
complete it to a parameter system one point at a time. This gives the
filtered upper bound for the actual pair, with its local lengths intact.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset
open scoped Classical
open P1 (K I)
open K1_13 (Row extend)
open K1_13_6 (GenericField)
open Koala6978.Jet4 (jetPoint5)
open Koala6978.Jet4.AlgGeo (cycleWeight cycleLength)
open Proof04 (tri chartSlices «Z»)
open Part23 (RegularMod Slices Upper)
variable {s:Scalar} {Γ Δ:Labels} {F:Row 4} {u:Solve14.SectionData}
  {b j:ℕ} {hb:2 ≤ b} {hj:3 ≤ j} {x z:Five}
  {L W:Submodule GenericField Five} {Q P:Ideal Five} {a:K}

def common (L:Submodule GenericField Five) (P:Ideal Five):=
  ∀ y ∈ L,y ∈ P

def face (F:Row 4) (x:Five):=graph F ⊔ Ideal.span {x}

def first (s:Scalar) (Γ:Labels) (F:Row 4) (x:Five)
    (L:Submodule GenericField Five):=
  Γ.filter fun a => ∃ P,(face F x).IsMinimalPrime P ∧ common L P ∧ P ≤ point s a

def middle (s:Scalar) (Δ:Labels) (F:Row 4) (W:Submodule GenericField Five):=
  Δ.filter fun a => ∃ Q:Ideal Five,Q.IsPrime ∧ graph F ≤ Q ∧ 4 ≤ Q.height ∧
    common W Q ∧ Q < point s a

def pts (s:Scalar) (a:K):=jetPoint5 (extend (s a))
def raw (F:Row 4) (x:Five):=tri (lifted F) (derived F) x
def pairCut (F:Row 4) (x z:Five):=raw F x ⊔ Ideal.span {z}
def restricted (s:Scalar) (Δ:Labels) (F:Row 4) (x z:Five):=
  atMarks Δ (pts s) (pairCut F x z)

theorem raw_le (F:Row 4) (x:Five):raw F x ≤ face F x:=
  sup_le_sup_right (Proof04.le_sat _ _) _

theorem face_le (hp:P.IsPrime) (hd:openCoord F ∉ P) (h:raw F x ≤ P) :
    face F x ≤ P:=
  sup_le (Proof04.sat_le hp hd (le_sup_left.trans h)) (le_sup_right.trans h)

structure GraphBase (F:Row 4):Prop where
  prime: (graph F).IsPrime
  height: (graph F).height = 2

theorem Geometry.base (geo:Geometry F u hb hj):GraphBase F:=
  ⟨geo.sizes.prime,geo.sizes.graphHeight⟩

theorem face_grow (geo:GraphBase F) (hx:x ∉ graph F)
    (hp:P.IsPrime) (le:face F x ≤ P):3 ≤ P.height:=by
  have lt:graph F < P:=lt_of_le_not_ge (le_sup_left.trans le)
    (fun h => hx (h (le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)))))
  exact grow (n:=2) geo.prime hp (by rw [geo.height]; norm_num) lt

theorem first_removed (geo:Geometry F u hb hj) (hx:x ∉ graph F) (hL:x ∈ L)
    (ha:a ∈ Γ \ first s Γ F x L) (hp:P.IsPrime) (hg:graph F ≤ P)
    (ht:P.height = 3) (le:P ≤ point s a): ∃ y ∈ L,y ∉ P:=by
  by_contra! h
  have hface:face F x ≤ P:=sup_le hg ((Ideal.span_singleton_le_iff_mem _).mpr (h x hL))
  have hm: (face F x).IsMinimalPrime P:=by
    refine ⟨⟨hp,hface⟩,?_⟩
    intro Q hQ hQP
    by_contra hn
    have bad:=grow (n:=3) hQ.1 hp (face_grow geo.base hx hQ.1 hQ.2) (lt_of_le_not_ge hQP hn)
    rw [ht] at bad
    norm_num at bad
  obtain ⟨h₁,h₂⟩:=mem_sdiff.mp ha
  exact h₂ (mem_filter.mpr ⟨h₁,P,hm,h,le⟩)

theorem residual_after (geo:Geometry F u hb hj)
    (hx:x ∉ graph F) (hL:x ∈ L) (W:Submodule GenericField Five)
    (s:Scalar) (Γ:Labels) :
    let Δ:=Γ \ first s Γ F x L
    Residual s (Δ \ middle s Δ F W) F L W:=by
  intro Δ
  constructor
  · intro a ha P hp hg ht le
    exact first_removed geo hx hL (mem_sdiff.mp ha).1 hp hg ht le
  · intro a ha P hp hg ht lt
    by_contra! h
    obtain ⟨h₁,h₂⟩:=mem_sdiff.mp ha
    exact h₂ (mem_filter.mpr ⟨h₁,P,hp,hg,ht,h,lt⟩)

def CutsFaces (s:Scalar) (Δ:Labels) (F:Row 4) (x z:Five):=
  ∀ P,(face F x).IsMinimalPrime P → (∃ a ∈ Δ,P ≤ point s a) → z ∉ P

theorem avoid_faces (s:Scalar) (Γ:Labels) (F:Row 4) (x:Five)
    (L:Submodule GenericField Five) :
    ∃ z ∈ L,CutsFaces s (Γ \ first s Γ F x L) F x z:=by
  apply choose_test L (face F x) (fun P => ∃ a ∈ Γ \ first s Γ F x L,P ≤ point s a)
  rintro P hP ⟨a,ha,h⟩
  by_contra! hc
  obtain ⟨h₁,h₂⟩:=mem_sdiff.mp ha
  exact h₂ (mem_filter.mpr ⟨h₁,P,hP,hc,h⟩)

theorem pair_grow (geo:GraphBase F) (hx:x ∉ graph F)
    (hz:CutsFaces s Δ F x z) (ha:a ∈ Δ) (hd:openCoord F ∉ point s a)
    (hQ:Q.IsPrime) (hle:pairCut F x z ≤ Q) (hm:Q ≤ point s a):4 ≤ Q.height:=by
  letI:=hQ
  have h:face F x ≤ Q:=face_le hQ (fun h => hd (hm h)) (le_sup_left.trans hle)
  obtain ⟨P,hP,hPQ⟩:=Ideal.exists_minimalPrimes_le h
  have lt:P < Q:=lt_of_le_not_ge hPQ (fun e => hz P hP ⟨a,ha,hPQ.trans hm⟩
    (e (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self z)))))
  exact grow (n:=3) hP.isPrime hQ (face_grow geo hx hP.isPrime hP.le) lt

theorem ends_at_mark (hQ:Q.IsPrime) (hp:P.IsPrime)
    (ht:4 ≤ Q.height) (hQP:Q < P) (hPM:P < point s a):False:=by
  have h5:=grow (n:=4) hQ hp ht hQP
  have h6:=grow (n:=5) hp (point_prime s a) h5 hPM
  have bad:=h6.trans (point_height s a)
  norm_num at bad

/-- The last auxiliary parameter can depend on the mark and has no
degree constraint. It is used solely to establish regularity. -/
theorem complete_at (geo:Geometry F u hb hj) (hx:x ∉ graph F)
    (hz:CutsFaces s Δ F x z) (ha:a ∈ Δ) (hd:openCoord F ∉ point s a)
    (le:pairCut F x z ≤ point s a) :
    ∃ t:Five,(inter (lifted F) (derived F) x z t).IsMinimalPrime (point s a):=by
  let M:=point s a
  have ex (Q:Ideal Five) (_: (pairCut F x z).IsMinimalPrime Q) (h:Q < M) :
      ∃ t ∈ M.restrictScalars GenericField,t ∉ Q:=
    Set.not_subset.mp (show ¬ (M:Set Five) ⊆ (Q:Set Five) from h.not_ge)
  obtain ⟨t,ht,avoid⟩:=choose_test (M.restrictScalars GenericField)
    (pairCut F x z) (fun Q => Q < M) ex
  refine ⟨t,⟨point_prime s a,sup_le le ((Ideal.span_singleton_le_iff_mem _).mpr ht)⟩,?_⟩
  intro P hp hPM
  by_contra hn
  have lt:P < M:=lt_of_le_not_ge hPM hn
  letI:=hp.1
  obtain ⟨Q,hQ,hQP⟩:=Ideal.exists_minimalPrimes_le (le_sup_left.trans hp.2:pairCut F x z ≤ P)
  have hQM:=lt_of_le_of_lt hQP lt
  have strict:Q < P:=lt_of_le_not_ge hQP (fun h => avoid Q hQ hQM
    (h (hp.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self t)))))
  exact ends_at_mark hQ.isPrime hp.1 (pair_grow geo.base hx hz ha hd hQ.isPrime hQ.le hQM.le)
    strict lt

theorem second_regular (geo:Geometry F u hb hj) (hx:x ∉ graph F)
    (hz:CutsFaces s Δ F x z) (hd: ∀ a ∈ Δ,openCoord F ∉ point s a)
    (le: ∀ a ∈ Δ,pairCut F x z ≤ point s a) :
    RegularMod (atMarks Δ (pts s) (raw F x)) z:=by
  intro r hr
  refine (mem_atMarks Δ (pts s)).mpr ?_
  intro a ha
  obtain ⟨t,hm⟩:=complete_at geo hx hz ha (hd a ha) (le a ha)
  let M:=rational (pts s a)
  letI:M.IsPrime:=rational_prime _
  let j:=algebraMap Five (Localization.AtPrime M)
  have h:j (z*r) ∈ (raw F x).map j:= (mem_atMarks Δ (pts s)).mp hr a ha
  rw [map_mul] at h
  have he: (Ideal.ofList ([lifted F,derived F,x] ++ [z] ++ [t])).IsMinimalPrime M:=by
    rw [list5]
    exact hm
  have reg:RegularMod ((raw F x).map j) (j z):=by
    unfold raw
    rw [← list3]
    exact cancel_at (pts s a) [lifted F,derived F,x] [t] z rfl he
  exact reg _ h

theorem first_upper (geo:Geometry F u hb hj) (hx:x ∉ graph F)
    (cost:Step (chartSlices GenericField hb hj) 133500 x) :
    Upper (chartSlices GenericField hb hj) (face F x) 2 (133500 * «Z» b j):=by
  have h:=Part23.cut_upper (d:=2) (RegularMod.of_prime geo.sizes.prime hx)
    (by decide:0 < 133500) (by decide:0 < 1)
    (fun n y hy => by rw [pow_one]; exact cost n y hy) geo.graphUpper
  simp only [Nat.cast_one,Nat.cast_ofNat,div_one] at h
  exact h

theorem middle_upper (geo:Geometry F u hb hj) (hx:x ∉ graph F)
    (cost:Step (chartSlices GenericField hb hj) 133500 x)
    (hz:CutsFaces s Δ F x z) (hz' :Step (chartSlices GenericField hb hj) 139125 z)
    (hd: ∀ a ∈ Δ,openCoord F ∉ point s a)
    (le: ∀ a ∈ Δ,pairCut F x z ≤ point s a) :
    Upper (chartSlices GenericField hb hj) (restricted s Δ F x z) 1
      (139125 * (133500 * «Z» b j)):=by
  have h:face F x ≤ atMarks Δ (pts s) (raw F x):=by
    refine sup_le ?_ (le_sup_right.trans (le_atMarks _ _ _))
    exact (sat_le_atMarks Δ (pts s) (openCoord F)
      (Part23.pairIdeal (lifted F) (derived F)) hd).trans
      (atMarks_mono Δ (pts s) le_sup_left)
  exact cut_atMarks (d:=1) ((first_upper geo hx cost).of_le h)
    (second_regular geo hx hz hd le) (by decide:0 < 139125) hz'

theorem clear_restriction (ha:a ∈ Δ) {y:Five} (hy:y ∈ restricted s Δ F x z) :
    ∃ d:Five,d ∉ point s a ∧ d*y ∈ pairCut F x z:=by
  let M:=rational (pts s a)
  letI:M.IsPrime:=rational_prime _
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl
    (Localization.AtPrime M) (pairCut F x z) y).mp ((mem_atMarks Δ (pts s)).mp hy a ha)

theorem middle_prime (geo:Geometry F u hb hj) (hx:x ∉ graph F)
    (hz:CutsFaces s Δ F x z) (ha:a ∈ Δ) (hd:openCoord F ∉ point s a)
    (hp:P.IsPrime) (le:pairCut F x z ≤ P) (lt:P < point s a) :
    (restricted s Δ F x z).IsMinimalPrime P:=by
  refine ⟨⟨hp,?_⟩,?_⟩
  · intro y hy
    obtain ⟨d,hnd,hd⟩:=clear_restriction ha hy
    exact (hp.mem_or_mem (le hd)).resolve_left (fun e => hnd (lt.le e))
  · intro Q hQ hQP
    by_contra hn
    have hle:pairCut F x z ≤ Q:= (le_atMarks Δ (pts s) _).trans hQ.2
    exact ends_at_mark hQ.1 hp (pair_grow geo.base hx hz ha hd hQ.1 hle (hQP.trans lt.le))
      (lt_of_le_not_ge hQP hn) lt

theorem middle_cover (geo:Geometry F u hb hj) (hx:x ∉ graph F)
    (hz:CutsFaces s Δ F x z) (xW:x ∈ W) (zW:z ∈ W)
    (hd: ∀ a ∈ Δ,openCoord F ∉ point s a)
    (ha:a ∈ middle s Δ F W) :
    ∃ P,(restricted s Δ F x z).IsMinimalPrime P ∧ common W P ∧ P ≤ point s a:=by
  obtain ⟨ha,P,hp,hg,_,hc,lt⟩:=mem_filter.mp ha
  have hle:pairCut F x z ≤ P:=
    sup_le ((raw_le F x).trans (sup_le hg ((Ideal.span_singleton_le_iff_mem _).mpr (hc x xW))))
      ((Ideal.span_singleton_le_iff_mem _).mpr (hc z zW))
  exact ⟨P,middle_prime geo hx hz ha (hd a ha) hp hle lt,hc,lt.le⟩

end
end Koala6979.Solve14
