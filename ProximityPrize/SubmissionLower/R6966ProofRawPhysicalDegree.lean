import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.R6966ProofPadeChart
import ProximityPrize.SubmissionLower.ListProofA
set_option Elab.async false

-- merged module R6966ProofPadeFiltered
section Merged_R6966ProofPadeFiltered

set_option Elab.async false

namespace Research6966.PadeFiltered
open Polynomial Finset Module
open K1_14 (Jet Shape Seeds FX L)
open K1_14_3 (SeedField SeedClosure fibreRow Parent Surface)
open K1_14_1 (PoleData CRTLift jetConstant)
open K1_14_1_4 (specialized rawPosition doubleMap substitute)
open PadeRank (Plane box positions)
open PadeChart (chart window)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false

private abbrev E:=SeedClosure

theorem base_change {A K M:Type*} [CommSemiring A] [Field K] [Field M]
    (g:A→+*K) (f:K→+*M) (a b u d:K) :
    (chart (f a) (f b) (f u) (f d)).toRingHom.comp (doubleMap (f.comp g)) =
    (doubleMap f).comp (substitute g (C (C a*Polynomial.X+C b))
      (C (C a)*Polynomial.X+C (C u*Polynomial.X+C d))) := by
  change (substitute (RingHom.id M) _ _).comp _ = _
  rw [K1_14_1_4.map_substitute,K1_14_1_4.substitute_map]
  simp only [RingHom.id_comp,doubleMap,coe_mapRingHom,Polynomial.map_C,Polynomial.map_X,map_add,map_mul]

/-- The two-dimensional physical window, including its partial top diagonal. -/
def physicalWindow (B J step W:ℕ) : Finset (ℕ×ℕ) :=
  (positions (B+1) (J+1)).filter (fun t=>step*t.2+(step-1)*t.1≤W)

private theorem compatibility {h} {D:PoleData h} (Crt:CRTLift D) :
    ∃ a b u d:E, a≠0 ∧ ∀ P:Jet,chart a b u d (fibreRow P)=
      doubleMap (algebraMap SeedField E) (specialized Crt P) := by
  obtain ⟨a,b,u,d,ne,form⟩:=K1_14_1_4.specialized_affine_form Crt
  let f:=algebraMap SeedField E
  refine ⟨f a,f b,f u,f d,(map_ne_zero f).mpr ne,?_⟩
  intro P
  change (chart _ _ _ _).toRingHom.comp (doubleMap (f.comp (algebraMap Seeds SeedField))) P =
    (doubleMap f).comp (specialized Crt).toRingHom P
  rw [form,base_change]

private theorem inject_chart (a b u d:E) (ne:a≠0) : Function.Injective (chart a b u d) := by
  apply (injective_iff_map_eq_zero (chart a b u d).toRingHom).mpr
  intro P hz
  by_contra pn
  exact (K1_14_1_4.affine_leading (RingHom.id E) Function.injective_id ne
    (b:=b) (C u*Polynomial.X+C d) pn).2.2 hz

private theorem window_rows {h W:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (U:Fin 2→ℕ) (a b₀ u d:E)
    (commute:∀ P:Jet,chart a b₀ u d (fibreRow P)=doubleMap (algebraMap SeedField E) (specialized Crt P)) :
    PadeBankRank.rows Crt word s W U ≤ (window E (physicalWindow s.B s.J (131071-h) W)).comap
      (chart a b₀ u d).toLinearMap := by
  let H:=PadeBankRank.rows Crt word s W U
  apply Submodule.span_le.mpr
  rintro _ ⟨P,hP,rfl⟩ j i outside
  have inH:PadeBankRank.fibre P∈H:=Submodule.subset_span ⟨P,hP,rfl⟩
  have after:=PadeChart.chart_box a b₀ u d _ _ (PadeBankRank.rows_shape Crt word s W U inH)
  by_cases pos:(j,i)∈positions (s.B+1) (s.J+1)
  · have heavy:W<(131071-h)*i+(131071-h-1)*j := by
      by_contra! valid
      exact outside (mem_filter.mpr ⟨pos,valid⟩)
    have zero:=P0_10_1.rawPosition_zero hp hl Crt word
      (KoalaRect.rectEvaluated_le Crt word s W U hP) j i heavy
    change ((chart a b₀ u d (fibreRow P)).coeff j).coeff i=0
    rw [commute]
    simp only [doubleMap,coe_mapRingHom,coeff_map]
    change algebraMap SeedField E (rawPosition Crt j i P)=0
    rw [zero,map_zero]
  · exact after j i pos

/-- A normalized physical row fits the same total-degree cap even in
native coordinates over the algebraic closure. The full triangular box
is invariant under the invertible affine chart. -/
theorem rows_weighted_degree {h W:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (U:Fin 2→ℕ) :
    PadeBankRank.rows Crt word s W U ≤
      box E (min s.B ((W+s.J)/(131071-h))+1) (s.J+1) := by
  classical
  obtain ⟨a,b,u,d,ne,commute⟩:=compatibility Crt
  let B:=min s.B ((W+s.J)/(131071-h))+1
  let M:=box E B (s.J+1)
  let T:Plane E→ₗ[E]Plane E:=(chart a b u d).toLinearMap
  have preserve:∀ Q∈M,T Q∈M:=fun Q hQ=>PadeChart.chart_box a b u d _ _ hQ
  let F:↥M→ₗ[E]M := T.restrict preserve
  have inj:Function.Injective F:=fun x y eq=>Subtype.ext (inject_chart a b u d ne (congrArg Subtype.val eq))
  have onto:Function.Surjective F:=LinearMap.surjective_of_injective inj
  intro Q hQ
  have phys:=window_rows hp hl Crt word s U a b u d commute hQ
  have fit:T Q∈M := by
    intro j i outside
    apply phys j i
    intro yes
    obtain ⟨pos,weight⟩:=mem_filter.mp yes
    have pos': j≤s.J ∧ i+j≤s.B := by simp [positions] at pos;omega
    change (131071-h)*i+(131071-h-1)*j≤W at weight
    have sum:(i+j)*(131071-h)≤W+j := by
      have off: (131071-h-1)*j+j = (131071-h)*j := by rw [←Nat.succ_mul];congr 1;omega
      rw [Nat.add_mul,Nat.mul_comm i _,Nat.mul_comm j _];omega
    have raw:i+j≤(W+s.J)/(131071-h) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    apply outside
    simp [positions,B];omega
  obtain ⟨R,eq⟩:=onto ⟨T Q,fit⟩
  have id:R.val=Q:=inject_chart a b u d ne (congrArg Subtype.val eq)
  exact id ▸ R.property

/-- Exact rectangular-bank bound for a graph on retained sheets. All support,
seed-axis and order hypotheses are obtained here from the benchmark's bank. -/
theorem graph_rank {h A W r b:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (small:r+1<K1.p) (cut:W+2*h*r<s.m*A)
    (innerShape:b≤s.B) (innerWeight:(131071-h)*b≤W)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    (ys:Finset E) (v:E→E) {G:Pade.Row E} (gp:G.primitive)
    (sheets:∀ y∈ys,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y=0) :
    finrank FX (KoalaRect.rectEvaluated Crt word s W U) +
      PadeRank.gain G.graphDegree ys.card (r+1) (b+1) (s.J+1)*KoalaRect.area U ≤
      (physicalWindow s.B s.J (131071-h) W).card*KoalaRect.area U := by
  classical
  obtain ⟨a,b₀,u,d,ne,commute⟩:=compatibility Crt
  let H:=PadeBankRank.rows Crt word s W U
  let S:=physicalWindow s.B s.J (131071-h) W
  let T:=chart a b₀ u d
  have inner:box E (b+1) (s.J+1) ≤ (window E S).comap T.toLinearMap := by
    intro Q bound j i outside
    have after:=PadeChart.chart_box a b₀ u d _ _ bound
    apply after j i
    intro hit
    have hi:i+j≤b ∧ j≤s.J := by simp [positions] at hit;omega
    apply outside
    have wt := Nat.mul_le_mul_left (131071-h) hi.1
    have lt:=Nat.mul_le_mul_right j (Nat.sub_le (131071-h) 1)
    rw [Nat.mul_add] at wt
    exact Finset.mem_filter.mpr ⟨by simp [positions];omega,by dsimp only;omega⟩
  have bank:=window_rows hp hl Crt word s U a b₀ u d commute (W:=W)
  have dim := PadeChart.filtered_gain gp ys v (fun y hy=>(sheets y hy).2)
    (r+1) (b+1) (s.J+1) S H T.toLinearMap (inject_chart _ _ _ _ ne) bank inner (by
      intro R mem y hy
      exact PadeBankRank.rows_contact Crt word U fits small cut geo pass (sheets y hy).1 R mem)
  have mult:=Nat.mul_le_mul_right (KoalaRect.area U) dim
  rw [Nat.add_mul] at mult
  exact (Nat.add_le_add_right (PadeBankRank.bank_dimension Crt word s W U) _).trans mult


/-- The exact rounded graph power is forced on the evaluated bank at
its physical cutoff before applying the integral divisibility theorem. -/
theorem forced_bank_layers {h W A r:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {s envelope:Shape} (U:Fin 2→ℕ)
    (fits:TerminalBanks.inside s envelope) (small:r+1<K1.p) (cut:W+2*h*r<s.m*A)
    {parents:Finset Surface} (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word A envelope q)
    (ys:Finset E) (v:E→E) {G:Pade.Row E} (gp:G.primitive)
    (sheets:∀ y∈ys,(∃ q∈parents,K1_14_3.OnSeedFibre q y (v y)) ∧ G.err v y=0)
    (many:2*G.graphDegree-1<ys.card) (b:ℕ) (bound:min s.B ((W+s.J)/(131071-h))≤b)
    {Q:Plane E} (mem:Q∈PadeBankRank.rows Crt word s W U) :
    G.polynomial^(Pade.layers G.graphDegree ys.card b s.J (r+1))∣Q := by
  by_cases zero:Q=0
  · rw [zero];exact dvd_zero _
  have boxMem:=rows_weighted_degree hp hl Crt word s U mem
  obtain ⟨degree,slope⟩:=(PadeRank.mem_box zero).mp boxMem
  apply Pade.forced_layers gp ys v (fun y hy=>(sheets y hy).2) Q _ _ _
    ((Nat.le_of_lt_succ degree).trans bound) (Nat.le_of_lt_succ slope) _ many
  intro y hy
  exact PadeBankRank.rows_contact Crt word U fits small cut geo pass (sheets y hy).1 Q mem


end
end Research6966.PadeFiltered

end Merged_R6966ProofPadeFiltered

-- merged module R6966ProofRawPhysicalDegree
section Merged_R6966ProofRawPhysicalDegree

set_option Elab.async false

namespace Research6966.RawPhysicalDegree
open Polynomial
open scoped Polynomial
noncomputable section

variable {k : Type*} [Field k]
private abbrev Jets (k : Type*) [Semiring k] := k[X][X]
private abbrev Raw (k : Type*) [Semiring k] := k[X][X][X]

/-- The outer indeterminate records physical weight. Two independent tags in
the coefficient ring retain the ordinate and slope positions. -/
def encode (u v : ℕ) : Raw k →+* (Jets k)[X] :=
  let c : k →+* Jets k := C.comp C
  let phys : k[X] →+* (Jets k)[X] := mapRingHom c
  let y : (Jets k)[X] := monomial u (monomial 0 (monomial 1 (1:k)))
  let slope : (Jets k)[X] := monomial v (monomial 1 (monomial 0 (1:k)))
  eval₂RingHom (eval₂RingHom phys y) slope

private theorem encode_term (u v j i a : ℕ) (c : k) :
    encode u v (monomial j (monomial i (monomial a c))) =
      monomial (a+u*i+v*j) (monomial j (monomial i c)) := by
  simp only [encode,coe_eval₂RingHom,eval₂_monomial,coe_mapRingHom,map_monomial,
    RingHom.comp_apply,←monomial_zero_left,monomial_pow,monomial_mul_monomial,
    zero_mul,one_mul,one_pow,mul_one,zero_add,add_zero]

theorem coeff_encode (u v : ℕ) (P : Raw k) (n j i : ℕ) :
    (((encode u v P).coeff n).coeff j).coeff i =
      if u*i+v*j≤n then (((P.coeff j).coeff i).coeff (n-(u*i+v*j))) else 0 := by
  classical
  induction P using Polynomial.induction_on' with
  | add F G hF hG =>
    simp only [map_add,coeff_add,hF,hG];split <;> simp
  | monomial l F =>
    induction F using Polynomial.induction_on' with
    | add F G hF hG =>
      simp only [map_add,coeff_add,hF,hG];split <;> simp
    | monomial m F =>
      induction F using Polynomial.induction_on' with
      | add F G hF hG =>
        simp only [map_add,coeff_add,hF,hG];split <;> simp
      | monomial b c =>
        rw [encode_term]
        by_cases hj : l=j
        · subst l
          by_cases hi : m=i
          · subst m
            by_cases eq : b+u*i+v*j=n
            · subst n;simp [coeff_monomial,show u*i+v*j≤b+u*i+v*j by omega,
                            show b+u*i+v*j-(u*i+v*j)=b by omega]
            · by_cases le : u*i+v*j≤n
              · have ne : b≠n-(u*i+v*j) := by omega
                simp [coeff_monomial,eq,le,ne]
              · simp [coeff_monomial,eq,le]
          · by_cases t : b+u*m+v*j=n <;> simp [coeff_monomial,hi,t]
        · by_cases t : b+u*m+v*l=n <;> simp [coeff_monomial,hj,t]

theorem encode_injective (u v : ℕ) : Function.Injective (encode (k:=k) u v) := by
  intro F G eq
  ext j i a
  have converted:=congrArg (fun p : (Jets k)[X] => ((p.coeff (a+u*i+v*j)).coeff j).coeff i) eq
  simpa only [coeff_encode,ite_eq_left (show u*i+v*j≤a+u*i+v*j by omega),
    show a+u*i+v*j-(u*i+v*j)=a by omega] using converted

def weight (u v : ℕ) (P : Raw k) := (encode u v P).natDegree

theorem bounded_iff (u v W : ℕ) (P : Raw k) :
    K1_14_1_4.Bounded u v W P ↔ weight u v P≤W := by
  constructor
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    ext j i
    rw [coeff_encode]
    split
    · rename_i hw
      by_contra ne
      have nonzero : ((P.coeff j).coeff i).coeff (n-(u*i+v*j))≠0 := by simpa using ne
      have := h j i _ nonzero
      omega
    · simp
  · intro h j i a nonzero
    by_contra! larger
    have vanish:=coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h larger)
    have z := congrArg (fun q:Jets k => (q.coeff j).coeff i) vanish
    apply nonzero
    simpa only [coeff_encode,ite_eq_left (show u*i+v*j≤a+u*i+v*j by omega),
      show a+u*i+v*j-(u*i+v*j)=a by omega,coeff_zero] using z

theorem weight_product (u v : ℕ) {F G : Raw k} (f:F≠0) (g:G≠0) :
    weight u v (F*G)=weight u v F+weight u v G := by
  simp only [weight,map_mul,natDegree_mul
    ((map_ne_zero_iff _ (encode_injective u v)).mpr f)
    ((map_ne_zero_iff _ (encode_injective u v)).mpr g)]

/-- Paying the primitive graph's weight at every forced division shrinks the
actual raw quotient. This conclusion is for integral raw rows. -/
theorem quotient_cap (u v W t : ℕ) {F G Q : Raw k} (nz : F≠0) (eq : F=G^t*Q)
    (bounded : K1_14_1_4.Bounded u v W F) :
    K1_14_1_4.Bounded u v (W-t*weight u v G) Q := by
  have prod : G^t*Q≠0 := eq ▸ nz
  have cap := (bounded_iff u v W F).mp bounded
  rw [eq,weight_product u v (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)] at cap
  have power:weight u v (G^t)=t*weight u v G := by simp [weight,natDegree_pow]
  rw [power] at cap
  apply (bounded_iff ..).mpr
  omega


/-- The complete integral bank pays the full raw weight of a graph factor
after clearing the two CRT poles. -/
theorem complete_graph_quotient {h : ℕ} (hpos : 0<h) (hh : h≤131070)
    {D : K1_14_1.PoleData h} (Crt : K1_14_1.CRTLift D) (word : K1.I→K1_14.L)
    {s W P} (mem : P∈K1_14_1.complete Crt word s W) (G Q : K1_14_1.RawSource) (t : ℕ)
    (gn : G≠0)
    (exact_div : K1_14_1.forward Crt P =
      K1_14_1.jetConstant ((K1_14_1.rawBlock D)^(s.B+s.J)) * (G^t*Q)) :
    K1_14_1_4.Bounded (131071-h) (131071-h-1)
      (W-t*weight (131071-h) (131071-h-1) G) Q := by
  obtain ⟨R,eq,bounded⟩:=P0_10_1.complete_raw_bounded hpos hh Crt word mem
  have pole : K1_14_1.jetConstant ((K1_14_1.rawBlock D)^(s.B+s.J)) ≠ 0 := by
    exact C_ne_zero.mpr (C_ne_zero.mpr ((K1_14_1_4.rawBlock_monic D).pow _).ne_zero)
  have desc := mul_left_cancel₀ pole (eq.symm.trans exact_div)
  by_cases zero : Q=0
  · subst Q;intro j i a ne;simp at ne
  · have rn : R≠0 := desc ▸ mul_ne_zero (pow_ne_zero _ gn) zero
    exact quotient_cap _ _ _ _ rn desc bounded

end
end Research6966.RawPhysicalDegree

end Merged_R6966ProofRawPhysicalDegree
