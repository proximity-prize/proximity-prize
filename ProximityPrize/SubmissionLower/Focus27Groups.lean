import ProximityPrize.SubmissionLower.Focus27Basis


set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxSynthPendingDepth 24
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Rise09
noncomputable section

/- The first-order part of allocation 01, adapted from the Part29 draft.
Only the ordinary rectangular and triangular bank interfaces are used.
The final avoiding row needs just the ordinate inequality. -/
namespace Source

open K1 (I K p node)
open K1_14 (Shape Jet Equation FX L liftPoly triangle shapeSum jetAt atX)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL evaluated evaluated_mono evaluated_shape)
open K1_14_2 (jetMarkHom UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree seedDegree_le)
open Lower6960.DifferentialContact (Native)
open Lower6960.HelperSource (cutoffCount)
open scoped BigOperators Classical
abbrev Model (u:P1.Words) (del:Finset I):=P1.ModelAt 33949 u del
abbrev Family {u:P1.Words} {del:Finset I} (M:Model u del) (Γ:Finset K):=
  P1.FamilyAt 179633 M Γ

variable {u:P1.Words} {del:Finset I} {M:Model u del} {Γ T:Finset K}

def word (M:Model u del):I → L:=fun i => algebraMap K L (M.word i)

theorem label_injective (M:Model u del):Function.Injective M.label:=
  fun _ _ e => sub_left_inj.mp e

theorem scalar_degree (F:Family M Γ) (γ:K) (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with hz | hd
  · simp [hz]
  · change ((F.scalar γ).natDegree:ℤ) ≤ (131072:ℤ) - 1 + M.overhead at hd
    omega

theorem lifted_degree (F:Family M Γ) (γ:K) (hγ:γ ∈ Γ) :
    (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat:=
  Polynomial.natDegree_map_le.trans (scalar_degree F γ hγ)

theorem lifted_hits (F:Family M Γ) (γ:K) (hγ:γ ∈ Γ) :
    ∀ i ∈ (F.mark γ hγ).bad.support,(liftPoly (F.scalar γ)).eval (nodeL i) = word M i:=by
  intro i hi
  unfold liftPoly nodeL word
  rw [Polynomial.eval_map,Polynomial.eval₂_hom,(F.mark γ hγ).scalar_hits i hi]

/-- Choose this once for the full family. The same two pole blocks, lift and
word are then available on every subset and at either agreement. -/
structure Chart (F:Family M Γ) where
  poles:PoleData M.overhead.toNat
  crt:CRTLift poles
  regular: ∀ j i,(poles.block j).eval (nodeL i) ≠ 0
  residues: ∀ γ ∈ Γ,MarkResidues poles (M.label γ) (F.scalar γ)
variable {F:Family M Γ}

theorem Chart.native (c:Chart F) {A W r:ℕ} {s:Shape} {P:Jet}
    (ha:A ≤ 179633) (inside:P ∈ evaluated c.crt (word M) s W)
    (width:W + 2 * M.overhead.toNat * r < s.m * A) (γ:K) (hγ:γ ∈ Γ) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r+1) P:=
  Lower6960.PrefixRows.contact_of_crt c.crt (word M) s P inside width c.regular
    (M.label γ) (F.scalar γ) (c.residues γ hγ) (lifted_degree F γ hγ)
    (F.mark γ hγ).bad.support (ha.trans (F.mark γ hγ).bad.agreement) (lifted_hits F γ hγ)

open P1_7 (Bank debit)
open P3_7_1 (BankOK)
open Research6966.HelperWindowPrefix (volume volume_eq_shapeSum)

/-- Total width before the node and pole losses. The two terms count
grades up through J and grades strictly above J, respectively. -/
def fullVolume (B J cutN w:ℕ):ℕ:=
  (3*cutN*(J+1)*(J+2) + J*(J+1)*(J+2) - 2*w*(J*(J+1)*(J+2)))/6 +
  ((B-J)*(2*cutN*(J+1)+J*(J+1)) - w*(J+1)*(B+J+1)*(B-J))/2

theorem fullVolume_eq (s:Shape) {cutN w:ℕ} (fit:s.J ≤ s.B)
    (narrow:s.J < w) (wide:s.B*w < cutN) :
    fullVolume s.B s.J cutN w = shapeSum s (fun q j => cutN+j-q*w):=by
  have top:min s.B ((cutN-1)/w) = s.B:=
    min_eq_left ((Nat.le_div_iff_mul_le (by omega:0 < w)).mpr (by omega))
  have eq:shapeSum s (fun q j => cutN+j-q*w) = volume cutN s.B s.J w:=by
    rw [volume_eq_shapeSum s cutN w narrow]
    unfold shapeSum
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun x => cutN + j - x) (Nat.mul_comm q w)
  rw [eq]
  unfold volume
  simp only [ite_eq_right (by omega:cutN ≠ 0),top,min_eq_right fit,
    ite_eq_right (Nat.lt_irrefl s.B),Nat.add_zero]
  <;> rfl

private theorem raw_width {s:Shape} {cutN h:ℕ} (wide:s.B * (131071-h) < cutN) :
    K1_14_1.rawWidthCond h s (cutN-1):=by
  intro q hq j _
  have:=Nat.mul_le_mul_right (131071-h) hq
  omega

/-- Triangular supply, with the explicit closed volume. No agreement
constant is embedded in the calculation of cutN. -/
theorem triangle_rank {h cutN:ℕ} {D:PoleData h} (Crt:CRTLift D) (w:I → L)
    (b:Bank) (ok:BankOK b) (hp:0 < h) (fit:b.shape.J ≤ b.shape.B)
    (narrow:b.shape.J < 131071-h) (wide:b.shape.B * (131071-h) < cutN) :
    triangle b.shape.U * fullVolume b.shape.B b.shape.J cutN (131071-h) ≤
      debit h b + ∑ W ∈ Finset.range cutN,Module.finrank FX (evaluated Crt w b.shape W):=by
  have floor:=Lower6960.HelperSource.crt_rank_floor Crt w b hp (by omega)
    ok.nodes ok.moment.1 ok.moment.2 (cutN-1) (raw_width (s:=b.shape) wide)
  unfold K1_14_1.rawVolumeAt at floor
  rw [show cutN-1+1 = cutN by omega] at floor
  rw [fullVolume_eq b.shape fit narrow wide]
  exact floor
/-- A positive margin gives a nonzero row and the reserved order on every
mark, including marks outside any subset subsequently selected. -/
theorem Chart.free_row (c:Chart F) (b:Bank) (ok:BankOK b) {A r:ℕ}
    (ha:A ≤ 179633) (hp:0 < M.overhead.toNat) (fit:b.shape.J ≤ b.shape.B)
    (narrow:b.shape.J < 131071-M.overhead.toNat)
    (wide:Lower6960.HelperSource.WidthGuard b A M.overhead.toNat r)
    (positive:debit M.overhead.toNat b <
      triangle b.shape.U * fullVolume b.shape.B b.shape.J
        (cutoffCount b.shape A M.overhead.toNat r) (131071-M.overhead.toNat)) :
    ∃ P ∈ evaluated c.crt (word M) b.shape (cutoffCount b.shape A M.overhead.toNat r-1),
      P ≠ 0 ∧ K1_14_3.RowCaps P b.shape ∧
        ∀ γ ∈ Γ,Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r+1) P:=by
  have floor:=triangle_rank c.crt (word M) b ok hp fit narrow
    (cutN:=cutoffCount b.shape A M.overhead.toNat r) wide
  obtain ⟨P,mem,ne⟩:=Lower6960.HelperSource.nonzero_of_supply c.crt (word M)
    b.shape (cutoffCount b.shape A M.overhead.toNat r) (by omega)
  exact ⟨P,mem,ne,evaluated_shape c.crt (word M) mem,
    c.native ha mem (Lower6960.FreeSource.buffered_fit b A _ r wide)⟩

/-- The offset is counted from zero in both sums. Separating the
partial sums bounds the recursion needed by any one closed calculation. -/
theorem append_sum (f:ℕ → ℕ) (n k:ℕ) :
    MiscMom.lp f (n+k) = MiscMom.lp f n + MiscMom.lp (fun i => f (n+i)) k:=by
  induction k with
  | zero => rfl
  | succ k ih =>
    change MiscMom.lp f (n+k) + f (n+k) =
      MiscMom.lp f n + (MiscMom.lp (fun i => f (n+i)) k + f (n+k))
    rw [ih,Nat.add_assoc]

theorem block_sum {f:ℕ → ℕ} {n prev:ℕ} (k total:ℕ)
    (old:MiscMom.lp f n = prev)
    (step:prev + MiscMom.lp (fun i => f (n+i)) k = total) :
    MiscMom.lp f (n+k) = total:=by
  rw [append_sum,old]
  exact step

theorem budget_from_sum (b j total tail:ℕ) (fit:2*j ≤ b)
    (sum:MiscMom.lp (fun i => ZPoleFast.tailTermF b j (Nat.add i 1)) (2*j) = tail)
    (test:Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b+1) (j+1) (b-j+1)) tail)
      total = true):P1_7_1.groupedPoleMoment b j ≤ total:=by
  apply ZPoleFast.certified_of_fast b j total fit
  have h:ZPoleFast.tailSumF b j (Nat.mul 2 j) = tail:=by
    unfold ZPoleFast.tailSumF Research6969.PhysicalWindow.Fast.lp
    unfold MiscMom.lp at sum
    exact sum
  rw [h]
  exact test


def upper:Bank:= ⟨⟨2000,2788,592,400000⟩,237206388080640,1635321538543⟩

set_option maxHeartbeats 6000000 in
private theorem upper_pole:P1_7_1.groupedPoleMoment 2788 592 ≤ 1635321538543:=by
  have partial0:MiscMom.lp (fun i => ZPoleFast.tailTermF 2788 592 (Nat.add i 1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 1629261664 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 12453916352 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 192 40424422944 partial2 (by decide +kernel)
  have partial4:=Source.block_sum 192 91922187901 partial3 (by decide +kernel)
  have partial5:=Source.block_sum 192 171064631684 partial4 (by decide +kernel)
  have partial6:=Source.block_sum 192 279733680927 partial5 (by decide +kernel)
  have partial7:=Source.block_sum 32 300702611895 partial6 (by decide +kernel)
  exact Source.budget_from_sum 2788 592 1635321538543 300702611895 (by decide) partial7 (by decide +kernel)

theorem upper_ok:BankOK upper:=by
  have six:=P1_7_1_2.six_nodeRows upper.shape (by decide) (by decide)
  have num:262144 * P1_7_1_2.sixPerNode (2000-2*592) 592 = 6*237206388080640:=by decide
  change 6 * P1_7_1.nodeRows upper.shape =
    262144 * P1_7_1_2.sixPerNode (2000-2*592) 592 at six
  exact ⟨Nat.eq_of_mul_eq_mul_left (by decide:0 < 6) (six.trans num),upper_pole,by decide⟩

open Lower6960.PowerLayers (quotient_rank forced_power)
open K1_14_2_2_2_1 (rowCaps_iff seedDegree_mul jetDegree_mul)
open Finset

/-- Number of pairs of nonnegative exponents of total degree < b and
slope degree < j. Either exclusive bound may be zero. -/
def jetSlots (b j:ℕ):ℕ:=
  let n:=min b j
  n*b - n*(n-1)/2

theorem jetSlots_eq (b j:ℕ) :
    (Research6966.PadeRank.positions b j).card = jetSlots b j:=by
  have hcard: (Research6966.PadeRank.positions b j).card =
      ∑ v ∈ range j,(b-v):=by
    rw [Research6966.PadeRank.positions,card_filter,sum_product]
    apply sum_congr rfl
    intro v _
    change (∑ i ∈ range b,if v+i < b then 1 else 0) = b-v
    rw [← card_filter]
    have eq: (range b).filter (fun i => v+i < b) = range (b-v):=by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [eq,card_range]
  let n:=min b j
  have cut: (∑ v ∈ range n,(b-v)) = ∑ v ∈ range j,(b-v):=by
    apply sum_subset (range_mono (min_le_right b j))
    intro v hv hn
    simp only [mem_range,n] at hv hn
    omega
  have total: (∑ v ∈ range n,(b-v)) + (∑ v ∈ range n,v) = n*b:=by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ range n,b:=sum_congr rfl fun v hv =>
        Nat.sub_add_cancel ((mem_range.mp hv).le.trans (min_le_left _ _))
      _ = n*b:=by simp
  rw [sum_range_id] at total
  rw [hcard,← cut]
  change (∑ v ∈ range n,(b-v)) = n*b - n*(n-1)/2
  omega

def layerLoss (s:Shape) (a d v k:ℕ):ℕ:=
  jetSlots (s.B+1-k*a) (s.J+1-k*d) * K1_14.slots s.U (k*v)

def avoidLoss (s:Shape) (a d v:ℕ):ℕ:=
  ∑ i ∈ range s.J,layerLoss s a d v (i+1)

private theorem layer_empty (s:Shape) {a d v i:ℕ} (hd:0 < d) (hi:s.J ≤ i) :
    layerLoss s a d v (i+1) = 0:=by
  have hd' :s.J+1 ≤ (i+1)*d:=
    (Nat.succ_le_succ hi).trans (by simpa using Nat.mul_le_mul_left (i+1) hd)
  simp [layerLoss,Nat.sub_eq_zero_of_le hd',jetSlots]

/-- A power of a common divisor reduces all three caps, even when
the slope degree of the divisor is larger than its lower bound. -/
theorem quotient_layer {h W k a d v:ℕ} {D:PoleData h}
    (Crt:CRTLift D) (w:I → L) (s:Shape) (hp:0 < h) (hi:h ≤ 131070)
    {G:Jet} (nz:G ≠ 0) (ja:a ≤ jetDegree G) (sd:d ≤ G.natDegree)
    (sv:v ≤ seedDegree G) (force: ∀ R ∈ evaluated Crt w s W,G^k ∣ R) :
    Module.finrank FX (evaluated Crt w s W) ≤ layerLoss s a d v k:=by
  have ju:k*v ≤ seedDegree (G^k):=by
    have pu:seedDegree (G^k) = k*seedDegree G:=P1_7_4_1.factorDegree_pow nz k 2
    rw [pu]
    exact Nat.mul_le_mul_left _ sv
  have pn:=pow_ne_zero k nz
  by_cases fit:k*v ≤ s.U
  · have jb:k*a ≤ jetDegree (G^k):=by
      have pb:jetDegree (G^k) = k*jetDegree G:=P1_7_4_1.factorDegree_pow nz k 0
      rw [pb]
      exact Nat.mul_le_mul_left _ ja
    have js:k*d ≤ (G^k).natDegree:=by
      rw [Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left _ sd
    have rank:=quotient_rank s h W (evaluated Crt w s W) (G^k) pn force
      (fun _ mem => evaluated_shape Crt w mem)
      (fun R mem ne => P0_10_1.leading_bound hp hi Crt w s W R mem ne)
    unfold layerLoss K1_14.slots
    rw [ite_eq_left fit,← jetSlots_eq]
    apply rank.trans
    apply Nat.mul_le_mul
    · apply card_le_card_of_injOn (fun z:ℕ × ℕ => (z.2,z.1))
      · intro z hz
        obtain ⟨_,j,l,_⟩:=mem_filter.mp hz
        change (z.2,z.1) ∈ Research6966.PadeRank.positions (s.B+1-k*a) (s.J+1-k*d)
        simp only [Research6966.PadeRank.positions,mem_filter,mem_product,mem_range]
        omega
      · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ same
        change (j,i) = (j',i') at same
        exact Prod.ext (congrArg Prod.snd same) (congrArg Prod.fst same)
    · unfold triangle
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul (by omega) (by omega)
  · have trivial:evaluated Crt w s W = ⊥ :=by
      apply bot_unique
      intro R mem
      apply (Submodule.mem_bot FX).mpr
      by_contra rn
      have cap:= ((rowCaps_iff R s).mp (evaluated_shape Crt w mem)).2.2
      obtain ⟨Q,eq⟩:=force R mem
      have qn:Q ≠ 0:=right_ne_zero_of_mul (eq ▸ rn)
      rw [eq,seedDegree_mul pn qn] at cap
      omega
    rw [trivial,finrank_bot]
    exact Nat.zero_le _

/-- Charge the loss using total jet degree and slope degree separately. -/
def Surplus (b:Bank) (h cutN a d v:ℕ):Prop:=
  debit h b + 2*h*avoidLoss b.shape a d v <
    triangle b.shape.U * fullVolume b.shape.B b.shape.J cutN (131071-h)

theorem no_forced_powers {h cutN a d v:ℕ} {D:PoleData h}
    (Crt:CRTLift D) (w:I → L) (b:Bank) (ok:BankOK b) (hp:0 < h)
    (fit:b.shape.J ≤ b.shape.B) (narrow:b.shape.J < 131071-h)
    (wide:b.shape.B*(131071-h) < cutN) (hd:0 < d) (margin:Surplus b h cutN a d v)
    {G:Jet} (nz:G ≠ 0) (ja:a ≤ jetDegree G) (sd:d ≤ G.natDegree)
    (sv:v ≤ seedDegree G) :
    ¬ (∀ W < cutN,∀ R ∈ evaluated Crt w b.shape W,G^((cutN-1-W)/(2*h)+1) ∣ R):=by
  intro force
  have floor:=triangle_rank Crt w b ok hp fit narrow wide
  have cost:=K1_13_4_4.cutoff_sum_le (W:=cutN-1) (n:=b.shape.J)
    (by omega:0 < 2*h) (fun W => Module.finrank FX (evaluated Crt w b.shape W))
    (fun i => layerLoss b.shape a d v (i+1))
    (fun W hw => quotient_layer Crt w b.shape hp (by omega) nz ja sd sv (force W (by omega)))
    (fun _ hi => layer_empty b.shape hd hi)
  rw [show cutN-1+1 = cutN by omega] at cost
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left cost (debit h b)))) margin

theorem common_power {h cutN:ℕ} {D:PoleData h} (Crt:CRTLift D) (w:I → L)
    (s:Shape) (hp:0 < h) (small:s.U < p) {G:Jet}
    (irr:Irreducible G) (slope:0 < G.natDegree) (seeded:UsesSeed G)
    (common: ∀ Q ∈ evaluated Crt w s (cutN-1),G ∣ Q) :
    ∀ W < cutN,∀ R ∈ evaluated Crt w s W,G^((cutN-1-W)/(2*h)+1) ∣ R:=by
  intro W hw R mem
  by_cases zero:R = 0
  · rw [zero]
    exact dvd_zero _
  have cap:= ((rowCaps_iff R s).mp (evaluated_shape Crt w mem)).2.2
  have top:R ∈ evaluated Crt w s (cutN-1):=
    evaluated_mono Crt w rfl rfl rfl le_rfl (by omega:W ≤ cutN-1) mem
  rw [Nat.add_comm _ 1]
  exact forced_power hp hw irr slope seeded zero (common R top) small
    ((seedDegree_le R s.U).mp cap)
    (fun i r bound => common _ (evaluated_mono Crt w rfl rfl rfl le_rfl bound
      (P0_10_1.evaluated_shift Crt w mem i r)))

theorem avoiding_row {h cutN a d v:ℕ} {D:PoleData h} (Crt:CRTLift D) (w:I → L)
    (b:Bank) (ok:BankOK b) (hp:0 < h) (fit:b.shape.J ≤ b.shape.B)
    (narrow:b.shape.J < 131071-h) (wide:b.shape.B*(131071-h) < cutN)
    (small:b.shape.U < p) (hd:0 < d) (margin:Surplus b h cutN a d v)
    {G:Jet} (irr:Irreducible G) (seeded:UsesSeed G)
    (ja:a ≤ jetDegree G) (sd:d ≤ G.natDegree) (sv:v ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt w b.shape (cutN-1),¬G ∣ Q:=by
  by_contra! common
  exact no_forced_powers Crt w b ok hp fit narrow wide hd margin irr.ne_zero ja sd sv
    (common_power (cutN:=cutN) Crt w b.shape hp small irr (hd.trans_le sd) seeded common)

theorem Chart.avoiding_contact (c:Chart F) (b:Bank) (ok:BankOK b) {A r a d v:ℕ}
    (ha:A ≤ 179633) (hp:0 < M.overhead.toNat) (fit:b.shape.J ≤ b.shape.B)
    (narrow:b.shape.J < 131071-M.overhead.toNat)
    (wide:Lower6960.HelperSource.WidthGuard b A M.overhead.toNat r)
    (small:b.shape.U < p) (hd:0 < d)
    (margin:Surplus b M.overhead.toNat (cutoffCount b.shape A M.overhead.toNat r) a d v)
    {G:Jet} (irr:Irreducible G) (seeded:UsesSeed G)
    (ja:a ≤ jetDegree G) (sd:d ≤ G.natDegree) (sv:v ≤ seedDegree G) :
    ∃ Q ∈ evaluated c.crt (word M) b.shape (cutoffCount b.shape A M.overhead.toNat r-1),
      (¬G ∣ Q) ∧ K1_14_3.RowCaps Q b.shape ∧
        ∀ γ ∈ Γ,Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (r+1) Q:=by
  obtain ⟨Q,mem,avoid⟩:=avoiding_row c.crt (word M) b ok hp fit narrow wide
    small hd margin irr seeded ja sd sv
  exact ⟨Q,mem,avoid,evaluated_shape c.crt (word M) mem,
    c.native ha mem (Lower6960.FreeSource.buffered_fit b A _ r wide)⟩

/-- The (2,2,1) test excludes two relatively prime common factors. -/
theorem no_two_common {h cutN:ℕ} {D:PoleData h} (Crt:CRTLift D) (w:I → L)
    (b:Bank) (ok:BankOK b) (hp:0 < h) (fit:b.shape.J ≤ b.shape.B)
    (narrow:b.shape.J < 131071-h) (wide:b.shape.B*(131071-h) < cutN)
    (small:b.shape.U < p) (margin:Surplus b h cutN 2 2 1)
    {G H:Jet} (cop:IsRelPrime G H)
    (g:Lower6960.PrefixRows.Common (evaluated Crt w b.shape (cutN-1)) G)
    (f:Lower6960.PrefixRows.Common (evaluated Crt w b.shape (cutN-1)) H):False:=by
  obtain ⟨ig,sg,ug,cg⟩:=g
  obtain ⟨ih,sh,uh,ch⟩:=f
  have nz:=mul_ne_zero ig.ne_zero ih.ne_zero
  have sd:2 ≤ (G*H).natDegree:=by
    rw [Polynomial.natDegree_mul ig.ne_zero ih.ne_zero]
    omega
  have ja:2 ≤ jetDegree (G*H):=by
    let P:=G*H
    have top: (P.coeff P.natDegree).coeff P.leadingCoeff.natDegree ≠ 0:=by
      rw [Polynomial.coeff_natDegree,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr nz)
    have hb:= (K1_14_2_2_2_1.jetDegree_le P _).mp le_rfl _ _ top
    exact sd.trans ((Nat.le_add_left _ _).trans hb)
  have sv:1 ≤ seedDegree (G*H):=by
    obtain ⟨j,i,pos⟩:=ug
    have h:= (seedDegree_le G _).mp le_rfl j i
    rw [seedDegree_mul ig.ne_zero ih.ne_zero]
    omega
  apply no_forced_powers Crt w b ok hp fit narrow wide (by decide:0 < 2) margin nz ja sd sv
  intro W hw R mem
  exact Lower6960.HelperPrefix.product_power cop
    (common_power (cutN:=cutN) Crt w b.shape hp small ig sg ug cg W hw R mem)
    (common_power (cutN:=cutN) Crt w b.shape hp small ih sh uh ch W hw R mem)

open K1_14_3 (Surface Parent SeedField)
open Research6966
open Lower6960.HelperSource (WidthGuard)

theorem owner_caps {h A r a v:ℕ} {D:PoleData h} (Crt:CRTLift D) (w:I → L)
    (b:Bank) (ok:BankOK b) (hp:0 < h) (fit:b.shape.J ≤ b.shape.B)
    (narrow:b.shape.J < 131071-h) (wide:WidthGuard b A h r)
    (small:b.shape.U < p) (char:r+1 < p) (pv:0 < v)
    (margin:Surplus b h (cutoffCount b.shape A h r) a 1 v)
    {G:Pade.Row SeedField} (N:PadeNativeQuotient.Native G) (gp:G.primitive)
    (ja:a ≤ G.graphDegree) (sv:v ≤ seedDegree N.poly)
    {parents:Finset Surface} {H:Equation} (witness:NativeWitnessBank.witnessed N parents H)
    {E:Shape} (paid:TerminalBanks.inside b.shape E)
    (geo: ∀ q ∈ parents,Parent q) (pass: ∀ q ∈ parents,TerminalBanks.Pass Crt w A E q) :
    (r+1)*H.natDegree ≤ b.shape.B + (G.graphDegree-1)*b.shape.J:=by
  have uses:UsesSeed N.poly:=by
    by_contra no
    unfold UsesSeed at no
    push Not at no
    have zero:= (seedDegree_le N.poly 0).mpr no
    omega
  obtain ⟨Q,mem,avoid⟩:=avoiding_row (cutN:=cutoffCount b.shape A h r) Crt w b ok hp fit
    narrow wide small (by decide:0 < 1) margin (NativeWitnessBank.irreducible N gp) uses
    (ja.trans_eq (HelperWeightCap.native_degree N gp).symm) (NativeGraphMarks.slope_degree N gp).ge sv
  have caps:= (rowCaps_iff Q b.shape).mp (evaluated_shape Crt w mem)
  have cut:=Lower6960.FreeSource.buffered_fit b A h r wide
  have div:=witness.2 Q b.shape.J (r+1) caps.2.1 (fun q hq =>
    TerminalBanks.retained_order Crt w (geo q hq) (pass q hq) paid char cut mem)
  have qs:= (seedDegree_le Q b.shape.U).mp caps.2.2
  have ns:= (seedDegree_le N.poly _).mp le_rfl
  have hn:=witness.1.primitive.ne_zero
  have joint (j:ℕ) (hj:j ∈ Q.support): (Q.coeff j).natDegree+j ≤ b.shape.B:=by
    have live: (Q.coeff j).coeff (Q.coeff j).natDegree ≠ 0:=by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj)
    exact (evaluated_shape Crt w mem _ _ live).1
  exact (NativeProjectedWitness.avoiding_widths N gp hn Q (r+1) b.shape.J b.shape.B
    (fun _ => b.shape.U) (fun _ => seedDegree N.poly) avoid caps.2.1 joint
    (fun j i _ => (MvPolynomial.degreeOf_le_totalDegree ..).trans (qs j i))
    (fun j i _ => (MvPolynomial.degreeOf_le_totalDegree ..).trans (ns j i)) div).1

/-- Restricting the seed cap keeps all node and pole moments. -/
def withSeeds (b:Bank) (u:ℕ):Bank:=
  ⟨⟨b.shape.m,b.shape.B,b.shape.J,u⟩,b.nodeRows,b.poleMoment⟩

theorem withSeeds_ok {b:Bank} (ok:BankOK b) (u:ℕ):BankOK (withSeeds b u):=
  ⟨ok.nodes,ok.moment⟩

private theorem computed_loss (s:Shape) (a v m:ℕ)
    (test:MiscMom.lp (fun i => layerLoss s a 1 v (i+1)) s.J = m) :
    avoidLoss s a 1 v = m:=by
  rw [MiscMom.lp_eq (fun i => layerLoss s a 1 v (i+1)) (fun i => layerLoss s a 1 v (i+1))
    (fun _ => rfl),
    P1_7_1_3.evaluate_eq] at test
  exact test

/- Adapted from our Crit07 UpperGlue margin estimate.
The coefficients of the full volume after multiplying by 6.
Allow five units for the first division and three for the second.
This lower bound even works when a subtraction is truncated. -/
private def slots6 (B J:ℕ):=
  3*(J+1)*(J+2) + 6*(B-J)*(J+1)

private def grade6 (B J:ℕ):=
  2*J*(J+1)*(J+2) + 3*(J+1)*(B+J+1)*(B-J)

private def slope6 (B J:ℕ):=
  J*(J+1)*(J+2) + 3*(B-J)*J*(J+1)

private theorem volume_lower (B J q w:ℕ) :
    q*slots6 B J + slope6 B J ≤ 6*fullVolume B J q w + w*grade6 B J + 8:=by
  have floors (x y u v:ℕ) :
      x+3*u ≤ 6*((x-y)/6+(u-v)/2)+(y+3*v)+8:=by omega
  calc
    _ = (3*q*(J+1)*(J+2)+J*(J+1)*(J+2)) +
        3*((B-J)*(2*q*(J+1)+J*(J+1))):=by unfold slots6 slope6; ring
    _ ≤ _:= (floors (3*q*(J+1)*(J+2)+J*(J+1)*(J+2)) (2*w*(J*(J+1)*(J+2)))
      ((B-J)*(2*q*(J+1)+J*(J+1))) (w*(J+1)*(B+J+1)*(B-J))).trans_eq
      (by unfold fullVolume grade6; ring)

private theorem grows {x y u v h:ℕ} (lo:2734 ≤ h)
    (start:x+2734*u < y+2734*v) (step:u ≤ v):x+h*u < y+h*v:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le lo
  rw [Nat.add_mul,Nat.add_mul]
  have le:=Nat.mul_le_mul_left k step
  omega

private theorem affine_margin {g n f q r c x y h V:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599)
    (volume: (q-2*h*r)*c + y ≤ 6*V + (131071-h)*x + 8)
    (start:g*(6*n+131071*x+8)+2734*(12*f+g*(2*r*c)) <
      g*(q*c+y)+2734*(g*x)) (step:12*f+g*(2*r*c) ≤ g*x) :
    g*n+2*h*f < g*V:=by
  have at_h:=grows lo start step
  have left:6*(g*n+2*h*f) + g*((131071-h)*x+8) + h*(g*x+g*(2*r*c)) =
      g*(6*n+131071*x+8)+h*(12*f+g*(2*r*c)):=by
    conv_rhs => rw [show 131071 = (131071-h)+h by omega]
    ring
  have cut:q ≤ q-2*h*r + 2*h*r:=by omega
  have right:g*(q*c+y)+h*(g*x) ≤
      6*(g*V) + g*((131071-h)*x+8) + h*(g*x+g*(2*r*c)):=by
    calc
      _ ≤ g*((q-2*h*r + 2*h*r)*c+y)+h*(g*x):=
        Nat.add_le_add_right (Nat.mul_le_mul_left g
          (Nat.add_le_add_right (Nat.mul_le_mul_right c cut) y)) _
      _ = g*((q-2*h*r)*c+y)+h*(g*x+g*(2*r*c)):=by ring
      _ ≤ g*(6*V+(131071-h)*x+8)+h*(g*x+g*(2*r*c)):=
        Nat.add_le_add_right (Nat.mul_le_mul_left g volume) _
      _ = _:=by ring
  rw [← left] at at_h
  have paid:=at_h.trans_le right
  omega

def marginCheck (b:Bank) (A r loss:ℕ):Prop:=
  let g:=triangle b.shape.U
  let c:=slots6 b.shape.B b.shape.J
  let x:=grade6 b.shape.B b.shape.J
  let y:=slope6 b.shape.B b.shape.J
  let u:=12*((b.shape.U+1)*b.poleMoment+loss) + g*(2*r*c)
  g*(6*b.nodeRows+131071*x+8)+2734*u < g*(b.shape.m*A*c+y)+2734*(g*x) ∧ u ≤ g*x

theorem margin_of_check (b:Bank) (A r loss:ℕ) {h:ℕ}
    (lo:2734 ≤ h) (hi:h ≤ 33599) (test:marginCheck b A r loss) :
    debit h b + 2*h*loss < triangle b.shape.U * fullVolume b.shape.B b.shape.J
      (cutoffCount b.shape A h r) (131071-h):=by
  unfold debit
  rw [Nat.mul_assoc (2*h),Nat.add_assoc,← Nat.mul_add]
  exact affine_margin (g:=triangle b.shape.U) (n:=b.nodeRows)
    (f:= (b.shape.U+1)*b.poleMoment+loss) (q:=b.shape.m*A) (r:=r) lo hi
    (volume_lower b.shape.B b.shape.J (b.shape.m*A-2*h*r) (131071-h)) test.1 test.2


def TailTest (b:Bank) (h A U a v r e:ℕ):Prop:=
  let t:=withSeeds b U
  TerminalBanks.inside t.shape b.shape ∧ t.shape.J ≤ t.shape.B ∧ t.shape.J < 131071-h ∧
    WidthGuard t A h r ∧ t.shape.U < p ∧ r+1 < p ∧ 0 < v ∧
    Surplus t h (cutoffCount t.shape A h r) a 1 v ∧
    t.shape.B + (a-1)*t.shape.J < (r+1)*e

theorem TailTest.exclude {h A U a v r e:ℕ} {b:Bank} {D:PoleData h}
    {Crt:CRTLift D} {w:I → L} (test:TailTest b h A U a v r e)
    (ok:BankOK b) (hp:0 < h)
    {G:Pade.Row SeedField} (N:PadeNativeQuotient.Native G) (gp:G.primitive)
    (deg:G.graphDegree = a) {parents:Finset Surface} {H:Equation}
    (witness:NativeWitnessBank.witnessed N parents H) (many:e ≤ H.natDegree)
    (geo: ∀ q ∈ parents,Parent q)
    (pass: ∀ q ∈ parents,TerminalBanks.Pass Crt w A b.shape q) :
    seedDegree N.poly < v:=by
  obtain ⟨paid,fit,narrow,wide,small,char,pv,margin,bound⟩:=test
  by_contra! high
  have lim:=owner_caps Crt w (withSeeds b U) (withSeeds_ok ok U) hp fit
    narrow wide small char pv margin N gp deg.ge high witness paid geo pass
  rw [deg] at lim
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left (r+1) many).trans lim)) bound

theorem upper_tail_1 {h:ℕ} (lo:2734 ≤ h) (hi:h ≤ 33599) :
    TailTest upper h 179613 25000 1 45 71 39:=by
  have partial0:MiscMom.lp (fun i => layerLoss (withSeeds upper 25000).shape 1 1 45 (i+1)) 0 = 0:=rfl
  have partial1:=Source.block_sum 192 51998942762978112 partial0 (by decide +kernel)
  have partial2:=Source.block_sum 192 63164995001456256 partial1 (by decide +kernel)
  have partial3:=Source.block_sum 192 63804394026622755 partial2 (by decide +kernel)
  have partial4:=Source.block_sum 16 63804394026622755 partial3 (by decide +kernel)
  have loss:=computed_loss (withSeeds upper 25000).shape 1 45 63804394026622755 partial4
  refine ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,?_,?_,
    by decide,by decide,by decide,?_,by decide⟩
  · change 592 < 131071-h
    omega
  · change 2788*(131071-h) < 2000*179613-2*h*71
    omega
  · unfold Surplus
    rw [loss]
    exact margin_of_check (withSeeds upper 25000) 179613 71 63804394026622755 lo hi
      (by unfold marginCheck; decide +kernel)

open Lower6960.PrefixRows (Common Prepared prepare)
/-- Select one helper simultaneously for all supplied free rows. The
unpowered helper has its own full contact on all marks. Stripped rows
recover their contact only off the exception. -/
theorem Chart.prepare_rows (c:Chart F) {ι:Type*} [Fintype ι]
    (P:ι → Jet) (s:ι → Shape) (W r ks:ι → ℕ)
    (b:Bank) (ok:BankOK b) {A t:ℕ} (ha:A ≤ 179633)
    (hp:0 < M.overhead.toNat) (fit:b.shape.J ≤ b.shape.B)
    (narrow:b.shape.J < 131071-M.overhead.toNat)
    (wide:WidthGuard b A M.overhead.toNat t) (small:b.shape.U < p)
    (two:Surplus b M.overhead.toNat (cutoffCount b.shape A M.overhead.toNat t) 2 2 1)
    (ne: ∀ i,P i ≠ 0)
    (mem: ∀ i,P i ∈ evaluated c.crt (word M) (s i) (W i))
    (width: ∀ i,W i + 2*M.overhead.toNat*r i < (s i).m*A)
    (power: ∀ i,r i+1 ≤ ks i*(t+1)) :
    ∃ out:Prepared P s ks (evaluated c.crt (word M) b.shape
        (cutoffCount b.shape A M.overhead.toNat t-1)) b.shape,
      ∀ γ ∈ Γ,
        let J:=RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))
        Native J (t+1) out.helper ∧
          (jetAt out.exception (M.label γ) (F.scalar γ) ≠ 0 →
            ∀ i,Native J (r i+1) (out.free i) ∧
              Native J (r i+1) (out.helper ^ ks i)):=by
  let cutN:=cutoffCount b.shape A M.overhead.toNat t
  let V:=evaluated c.crt (word M) b.shape (cutN-1)
  have positive:debit M.overhead.toNat b <
      triangle b.shape.U * fullVolume b.shape.B b.shape.J cutN (131071-M.overhead.toNat):=
    lt_of_le_of_lt (Nat.le_add_right _ _) two
  obtain ⟨Q,hQ,nq,_,_⟩:=c.free_row b ok ha hp fit narrow wide positive
  obtain ⟨out⟩:=prepare P s ks V b.shape ne
    (fun i => evaluated_shape c.crt (word M) (mem i)) ⟨Q,hQ,nq⟩
    (fun _ e => evaluated_shape c.crt (word M) e)
    (fun _ _ g f cop => no_two_common (cutN:=cutN) c.crt (word M) b ok hp fit narrow wide
      small two cop g f)
  refine ⟨out,?_⟩
  intro γ hγ
  have good (R:Jet) (e:R ∈ V) :
      Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (t+1) R:=
    c.native ha e (Lower6960.FreeSource.buffered_fit b A _ t wide) γ hγ
  refine ⟨good _ out.helper_mem,?_⟩
  intro regular i
  refine out.contacts i _ (RingHom.ker_isPrime _) ?_ (r i+1) (t+1) (power i)
    (c.native ha (mem i) (width i) γ hγ) good
  intro trapped
  exact regular (by simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp trapped)

end Source

open Finset Polynomial
open scoped Polynomial Classical BigOperators
open K1 (K I p)
open K1_14 (Shape L Jet FX Seeds Equation atX graphEval jetAt liftPoly)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2 (mass Fits dot)
open K1_14_3 (SeedClosure SeedField Surface Parent ProjectedProduct)
open Research6966 Research6969
open Pade.Native (Sep sheets)
open Part31 (hits degreeCap terminal)

def axes:Fin 2 → ℕ:=fun _ => 200000

section Bank
variable {h:ℕ} {D:PoleData h}

/-- The input to the pivot argument is the rank of the physical rectangle,
including the node and pole debits on this same chart. -/
theorem supply (crt:CRTLift D) (w:I → L) (lo:2734 ≤ h) (hi:h ≤ 33599) :
    Koala6979.Part46.Supply h (fun W => Module.finrank FX
      (KoalaRect.rectEvaluated crt w terminal W axes)):=by
  have guard:K1_14_1.rawWidthCond h terminal 359225999:=by
    intro q hq j _
    change q ≤ 2788 at hq
    exact (Nat.mul_le_mul_right (131071-h) hq).trans (by omega)
  have ok:=Source.upper_ok
  apply Koala6979.Part46.supply_of_rectangle
  exact KoalaRect.rectRankFloor (by omega:0 < h) (by omega) (hi.trans_lt (by decide))
    crt w terminal 359225999 axes (by decide) (by decide) guard
    (nodes:=237206388080640) (moment:=1635321538543)
    ok.nodes.le ok.moment.1

/-- All choices of forty distinct ordinates, and all their possible slopes,
are controlled by the same descended affine law. -/
theorem native_line (crt:CRTLift D) (w:I → L) (lo:2734 ≤ h) (hi:h ≤ 33599)
    {S:Finset Surface} (geo: ∀ q ∈ S,Parent q)
    (pass: ∀ q ∈ S,TerminalBanks.Pass crt w hits terminal q)
    {f:Equation} (proj:ProjectedProduct S f) (big:40 ≤ f.natDegree) :
    ∃ G:Pade.Row SeedField,G.primitive ∧ G.graphDegree = 1 ∧
      Pade.Controls (G.map (algebraMap SeedField Sep)) (sheets S) 2:=by
  have live:S.Nonempty:=by
    by_contra empty
    have d:f ∣ 1:=NativeOrdinateMass.divides_of_member proj
      (fun q mem => (empty ⟨q,mem⟩).elim)
    have le:=natDegree_le_of_dvd d one_ne_zero
    rw [natDegree_one] at le
    omega
  obtain ⟨g,s,v,pg,size,actual⟩:=Pade.Native.projected_sheets S live geo
  have large:40 ≤ s.card:=by rw [size,NearTerminal.same_degree pg proj]; exact big
  obtain ⟨t,sub,card⟩:=exists_subset_card_eq large
  have start: ∃ (s:Finset Sep) (v:Sep → Sep),s.card = 40 ∧
      ∀ x ∈ s,sheets S x (v x):= ⟨t,v,card,fun x hx => actual x (sub hx)⟩
  let incl:L →+* SeedField:=
    ((algebraMap Seeds SeedField).comp MvPolynomial.C).comp (algebraMap L FX)
  letI:Infinite SeedField:=Infinite.of_injective incl incl.injective
  letI:Infinite Sep:=
    Infinite.of_injective (algebraMap SeedField Sep) (algebraMap SeedField Sep).injective
  let emb:Sep →+* SeedClosure:= (separableClosure SeedField SeedClosure).val.toRingHom
  let R:=fun W => Module.finrank FX (KoalaRect.rectEvaluated crt w terminal W axes)
  let V:=fun W => PadeBankRank.rows crt w terminal W axes
  have inside:TerminalBanks.inside terminal terminal:=
    ⟨by decide,le_rfl,le_rfl,le_rfl⟩
  obtain ⟨B,bp,bd,bc⟩:=Koala6979.Part46.window_control emb lo hi R V (supply crt w lo hi)
    (fun W _ => PadeBankRank.bank_dimension crt w terminal W axes)
    (fun W _ => PadeBankRank.rows_shape crt w terminal W axes)
    (sheets S) start (by
      intro W _ r small cut y z sheet
      exact PadeBankRank.rows_contact crt w (s:=terminal) (W:=W) (r:=r)
        (A:=hits) axes inside small cut geo pass
        (y:= (y:SeedClosure)) (v:= (z:SeedClosure)) ((Pade.Native.sheets_iff S y z).mp sheet))
  obtain ⟨G,gp,deg,control⟩:=Pade.descend_control (K:=SeedField) (sheets S)
    40 2 (by decide) start (fun σ _ _ hs => Pade.Native.stable S σ hs) bp bc
  exact ⟨G,gp,deg.trans bd,control⟩

structure UpperSplit (S:Finset Surface) (f:Equation) where
  G:Pade.Row SeedField
  N:PadeNativeQuotient.Native G
  H:Equation
  J:Equation
  gp:G.primitive
  degree:G.graphDegree = 1
  full:ProjectedProduct S f
  seen:NativeWitnessBank.witnessed N (NearBook.owning N.poly S) H
  off:JointProjection.Product (NearBook.outside N.poly S) J
  offCap:J.natDegree ≤ 1
  floor:39 ≤ H.natDegree

theorem split_upper (crt:CRTLift D) (w:I → L) (lo:2734 ≤ h) (hi:h ≤ 33599)
    {S:Finset Surface} (geo: ∀ q ∈ S,Parent q)
    (pass: ∀ q ∈ S,TerminalBanks.Pass crt w hits terminal q)
    {f:Equation} (proj:ProjectedProduct S f) (big:40 ≤ f.natDegree) :
    Nonempty (UpperSplit S f):=by
  obtain ⟨G,gp,deg,control⟩:=native_line crt w lo hi geo pass proj big
  obtain ⟨N⟩:=PadeNativeQuotient.exists_native gp
  obtain ⟨H,J,owned,off,cap,total⟩:=
    NearTerminal.partition geo proj 2 (by omega) N gp control
  rw [deg] at cap
  exact ⟨⟨G,N,H,J,gp,deg,proj,owned,off,cap,by omega⟩⟩

end Bank


section Cost

open Lower6960
open RetainedShortening (Word)
open RetainedCompression (view view_y view_z ordinate parameter MarkedFiber atNode
  specialize evaluate evaluate_view height abscissa_le_height box_iff)
open Near6969Compression (heightCap)
open CurvatureSquares (Ordinate zView xView ordEval)
open MarkedEvaluation (rate)

private theorem votes:CurvatureVotes.VoteScale hits degreeCap 18:=
  Or.inl (by decide)

variable {w:I → K} {s:K → K[X]} {T:Finset K}

private theorem read_node {P:Ordinate} {z:L} {f:K[X]}
    (root:MarkedFiber P z (liftPoly f)) (i:I) :
    ((atNode P i).map (evalRingHom z)).eval (algebraMap K L (f.eval (K1.node i))) = 0:=by
  let x:=algebraMap K L (K1.node i)
  have commute: (atNode P i).map (evalRingHom z) = (specialize P z).map (evalRingHom x):=by
    apply Polynomial.ext
    intro j
    simp only [specialize,atNode,coeff_map,coe_evalRingHom,coe_mapRingHom]
    exact CurvatureSquares.node_eval _ _ _
  have val: (liftPoly f).eval x = algebraMap K L (f.eval (K1.node i)):=
    Polynomial.eval_map_apply (f:=algebraMap K L) (p:=f) (x:=K1.node i)
  rw [commute,← val]
  exact (Polynomial.eval_map_apply (f:=evalRingHom x) (p:=specialize P z)
    (x:=liftPoly f)).trans (by rw [root.root,map_zero])

/-- The pure case can be priced directly from the specialization. At each
node either the received value cuts out the hits, or the leading coefficient
cuts out the misses. -/
private theorem pure_count (W:Word hits degreeCap w s T) {z:K → L}
    (inj:Function.Injective z) {P:Ordinate} (irr:Irreducible P)
    (pos:0 < P.natDegree) (lin:RetainedLinear.GeometricallyLinear P)
    (marks: ∀ γ ∈ T,MarkedFiber P (z γ) (liftPoly (s γ))) :
    T.card ≤ 18 * (zView P).natDegree + 1:=by
  have pure:=RetainedLinear.pure_of_geometrically_linear w P irr pos lin
  apply CurvatureVotes.minority_count W (by decide) votes
  intro i
  let Q:=atNode P i
  let a:=C (algebraMap K L (w i))
  have coeffs (j:ℕ): (Q.coeff j).natDegree ≤ (zView P).natDegree:=by
    simp only [Q,atNode,coeff_map,coe_evalRingHom]
    exact (CurvatureSquares.node_height ..).trans (CurvatureSquares.coeff_caps P j).2
  by_cases zero:Q.eval a = 0
  · right
    have hn:Q ≠ 0:=CurvatureSquares.node_ne P irr pos _
    refine (CurvatureSquares.root_count inj.injOn Q.leadingCoeff
      (leadingCoeff_ne_zero.mpr hn) ?_).trans (by simpa only [coeff_natDegree] using coeffs Q.natDegree)
    intro γ hγ
    obtain ⟨mem,miss⟩:=mem_filter.mp hγ
    have root:=read_node (marks γ mem) i
    have eq:Q = C Q.leadingCoeff * (Polynomial.X - C a)^P.natDegree:=pure i zero
    change (Q.map (evalRingHom (z γ))).eval (algebraMap K L ((s γ).eval (K1.node i))) = 0 at root
    rw [eq] at root
    simp only [a,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_sub,eval_X,
      coe_evalRingHom] at root
    exact (mul_eq_zero.mp root).resolve_right
      (pow_ne_zero _ (sub_ne_zero.mpr ((algebraMap K L).injective.ne miss)))
  · left
    have bound: (Q.eval a).natDegree ≤ (zView P).natDegree:=by
      rw [eval_eq_sum,Polynomial.sum_def]
      refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
      dsimp only [a]
      rw [← C_pow]
      exact (natDegree_mul_C_le ..).trans (coeffs j)
    refine (CurvatureSquares.root_count inj.injOn _ zero ?_).trans bound
    intro γ hγ
    obtain ⟨mem,hit⟩:=mem_filter.mp hγ
    have root:=read_node (marks γ mem) i
    rw [hit] at root
    have eq:=Polynomial.eval_map_apply (f:=evalRingHom (z γ)) (p:=Q) (x:=a)
    simp only [coe_evalRingHom,a,eval_C] at eq
    exact eq.symm.trans root

private theorem rate_lower {n:ℕ} (low:3 ≤ n) (high:n ≤ 39) :
    14 * n ≤ rate n:=
  (by decide +kernel: ∀ i:Fin 40,3 ≤ i.val → 14 * i.val ≤ rate i.val)
    ⟨n,by omega⟩ low

/-- A large height forces a second equation. The bounded-height branch
uses the first disjunct of TameBand at the actual irreducible degree. -/
theorem factor_count (W:Word hits degreeCap w s T) {z:K → L}
    (inj:Function.Injective z) {P:Ordinate} (irr:Irreducible P)
    {n:ℕ} (low:3 ≤ n) (high:n ≤ 39) (deg:P.natDegree ≤ n)
    (marks: ∀ γ ∈ T,MarkedFiber P (z γ) (liftPoly (s γ))) :
    T.card ≤ rate n * (zView P).natDegree + (n-1)*P.natDegree:=by
  rcases T.eq_empty_or_nonempty with empty | ⟨γ,hγ⟩
  · simp [empty]
  have pos:0 < P.natDegree:=RetainedCompression.no_zero_degree (marks γ hγ)
  have base:P.natDegree ≤ (n-1)*P.natDegree:=Nat.le_mul_of_pos_left _ (by omega)
  have r:=rate_lower low high
  have minor:18 ≤ rate n:=by omega
  have easy (hc:T.card ≤ 18 * (zView P).natDegree + P.natDegree) :
      T.card ≤ rate n * (zView P).natDegree + (n-1)*P.natDegree:=
    hc.trans (Nat.add_le_add (Nat.mul_le_mul_right _ minor) base)
  by_cases fixed: (zView P).natDegree = 0
  · have distinct:Set.InjOn (fun γ => liftPoly (s γ)) (T:Set K):=
      (Polynomial.map_injective _ (algebraMap K L).injective).comp_injOn W.distinct
    exact easy ((RetainedCompression.constant_price P T z _ distinct fixed marks).trans
      (Nat.le_add_left ..))
  have roots (x:K) (hx:x ∈ T) :
      ordEval (z x) ((s x).map (algebraMap K L)) P = 0:=by
    change P.eval₂ (mapRingHom (evalRingHom (z x))) (liftPoly (s x)) = 0
    rw [← eval_map]
    exact (marks x hx).root
  by_cases line:P.natDegree = 1
  · apply easy
    rw [line]
    exact CurvatureSquares.irreducible_linear_node W (algebraMap K L) z inj.injOn
      (by decide) votes P irr line roots
  let Q:=view.symm P
  have ir:Irreducible Q:= (MulEquiv.irreducible_iff view.symm).mpr irr
  have back:view Q = P:=RingEquiv.apply_symm_apply ..
  have y:Q.degreeOf ordinate = P.natDegree:=by rw [← view_y,back]
  have v:Q.degreeOf parameter = (zView P).natDegree:=by rw [← view_z,back]
  by_cases tall:heightCap P.natDegree degreeCap < height degreeCap Q
  · let f:=fun i:T => liftPoly (s i.val)
    let u:=fun i:T => z i.val
    have bounded (i:T): (f i).natDegree ≤ degreeCap:=by
      simpa only [f,liftPoly,natDegree_map_eq_of_injective (algebraMap K L).injective]
        using W.degree i.val i.property
    have root (i:T):evaluate (u i) (f i) Q = 0:=by
      rw [evaluate_view,back]
      exact (marks i.val i.property).root
    obtain ⟨G,_,avoid,caps,_,van⟩:=
      Near6969Compression.escape u f degreeCap (by decide) bounded Q ir.ne_zero
        (by omega:2 ≤ P.natDegree) y v root tall
    obtain ⟨gy,gv⟩:= (box_iff _ _ _).mp caps
    have count:=Near6969Compression.proper_cut_price T z (fun x => liftPoly (s x))
      inj.injOn Q G ir avoid pos y v gy gv (fun i hi => root ⟨i,hi⟩) (fun i hi => van ⟨i,hi⟩)
    exact count.trans ((Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 14 deg).trans r)).trans
      (Nat.le_add_right ..))
  have bounded:=Nat.le_of_not_gt tall
  by_cases two:P.natDegree = 2
  · have dx:=abscissa_le_height Q degreeCap
    rw [back] at dx
    have tame:2 * (xView P).natDegree < p:=
      (Nat.mul_le_mul_left _ (dx.trans bounded)).trans_lt (by rw [two]; decide)
    apply easy
    rw [two]
    exact CurvatureSquares.degree_two_count W (algebraMap K L) z inj.injOn
      (by decide) votes P irr two tame roots
  by_cases lin:RetainedLinear.GeometricallyLinear P
  · exact easy ((pure_count W inj irr pos lin marks).trans (Nat.add_le_add_left pos _))
  have estimate:=MarkedEvaluation.nonlinear_near6969 degreeCap T z inj
    (fun x => liftPoly (s x)) Q ir (by omega) (Or.inl ⟨by omega,le_rfl⟩)
    (by omega) (by rw [y]; exact bounded) (by rw [back]; exact lin)
    (by rw [back]; exact marks)
  rw [y,v] at estimate
  exact estimate.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Near6969FactorPrice.rate_mono deg))
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right deg 1)))

theorem integral_count (W:Word hits degreeCap w s T) {z:K → L}
    (inj:Function.Injective z) {P:Ordinate} (nz:P ≠ 0)
    {n:ℕ} (low:3 ≤ n) (high:n ≤ 39) (deg:P.natDegree ≤ n)
    (marks: ∀ γ ∈ T,MarkedFiber P (z γ) (liftPoly (s γ))) :
    T.card ≤ rate n * (zView P).natDegree + (n-1)*P.natDegree:=by
  refine RetainedCompression.aggregate P T z (fun x => liftPoly (s x)) (rate n) (n-1)
    nz marks ?_
  intro Q ir dvd U sub localMarks
  have restricted:Word hits degreeCap w s U:=
    ⟨W.distinct.mono sub,fun γ hγ => W.degree γ (sub hγ),fun γ hγ => W.hits γ (sub hγ)⟩
  exact factor_count restricted inj ir low high ((natDegree_le_of_dvd dvd nz).trans deg) localMarks

end Cost


/-- Cost of all 39 available degrees at one seed bound. The axis cap
uses the total-degree certificate before specializing the Frobenius graph. -/
def fullCost (v:ℕ):=13568 * (p*v) + 1482

private theorem scaled_cost {e:ℕ} (pos:0 < e) (upper:e ≤ 39) (v:ℕ) :
    39 * ((2*e-1)*(p*v) +
      (Lower6960.MarkedEvaluation.rate (max 3 e)*(p*v) + (max 3 e-1)*e)) ≤
        e * fullCost v:=by
  have bound:39*((2*e-1)+Lower6960.MarkedEvaluation.rate (max 3 e)) ≤ e*13568:=
    (by decide +kernel: ∀ i:Fin 40,0 < i.val →
      39*((2*i.val-1)+Lower6960.MarkedEvaluation.rate (max 3 i.val)) ≤ i.val*13568)
      ⟨e,by omega⟩ pos
  have gap:39 * (max 3 e - 1) ≤ 1482:=by omega
  unfold fullCost
  calc
    _ = 39*((2*e-1)+Lower6960.MarkedEvaluation.rate (max 3 e))*(p*v) +
          39*(max 3 e-1)*e:=by ring
    _ ≤ e*13568*(p*v) + 1482*e:=Nat.add_le_add
      (Nat.mul_le_mul_right _ bound) (Nat.mul_le_mul_right _ gap)
    _ = _:=by ring

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 33949 u del}
  {Γ T:Finset K}

def Incident (F:P1.FamilyAt 179633 M Γ) (q:Surface) (γ:K):Prop:=
  ∀ P ∈ q.asIdeal,jetAt P (M.label γ) (F.scalar γ) = 0

def RootAt (F:P1.FamilyAt 179633 M Γ) (f:Equation) (γ:K):Prop:=
  (f.map (graphEval (M.label γ))).eval (atX (F.scalar γ)) = 0

theorem restricted_word (F:P1.FamilyAt 179633 M Γ)
    (hi:M.overhead.toNat ≤ 33599) (sub:T ⊆ Γ) :
    RetainedShortening.Word hits degreeCap M.word F.scalar T:=by
  refine ⟨F.distinct.mono sub,?_,?_⟩
  · intro γ hγ
    rcases (F.mark γ (sub hγ)).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at bound
      change (F.scalar γ).natDegree ≤ 164670
      omega
  · intro γ hγ
    let m:=F.mark γ (sub hγ)
    exact ⟨m.bad.support,Part31.reduced_support F (sub hγ),m.scalar_hits⟩

/-- Scaled single-projection estimate, valid also for the empty product. -/
theorem root_count (F:P1.FamilyAt 179633 M Γ)
    (hi:M.overhead.toNat ≤ 33599) (sub:T ⊆ Γ)
    {f:Equation} (prim:f.IsPrimitive)
    (sep: (f.map (algebraMap Seeds SeedField)).Separable)
    (grade:f.natDegree ≤ 39) {v:ℕ} (small:v ≤ 10000)
    (cap:K1_14_4.seedDegree f ≤ v)
    (roots: ∀ γ ∈ T,RootAt F f γ) :
    39*T.card ≤ f.natDegree * fullCost v:=by
  by_cases zero:f.natDegree = 0
  · have unit:=JointOwnership.zero_grade_unit prim zero
    have empty:T = ∅ :=by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ mem
      have non:IsUnit ((f.map (graphEval (M.label γ))).eval (atX (F.scalar γ))):=
        (unit.map (mapRingHom (graphEval (M.label γ)))).map (evalRingHom (atX (F.scalar γ)))
      exact non.ne_zero (roots γ mem)
    simp [empty]
  have pos:=Nat.pos_of_ne_zero zero
  have total:= (K1_14_4.seedDegree_le_iff ..).mp cap
  have axis (i:Fin 2):KoalaRect.axisDegree f i ≤ v:=
    (KoalaRect.axisDegree_le_iff ..).mpr fun n =>
      (MvPolynomial.degreeOf_le_totalDegree _ _).trans (total n)
  have det: (2*f.natDegree-1) * KoalaRect.axisDegree f 0 < p:=
    (Nat.mul_le_mul (by omega:2*f.natDegree-1 ≤ 77) ((axis 0).trans small)).trans_lt
      (by decide)
  have limit (i:ℕ) :
      ((Lower6960.RetainedCompression.project f).coeff i).natDegree ≤ p*v:=
    (NativeMarkedTariff.coeff_cap total (axis 0) (axis 1) i).trans (min_le_left ..)
  have inj:Function.Injective M.label:=fun _ _ eq => sub_left_inj.mp eq
  obtain ⟨U,P,inc,pn,pe,wide,marks,split⟩:=NativeMarkedTariff.split
    M.label F.scalar inj.injOn pos sep limit det (T:=T) roots
  let n:=max 3 f.natDegree
  have count:=integral_count (restricted_word F hi (inc.trans sub))
    ((algebraMap K L).injective.comp inj) pn (n:=n) (le_max_left ..)
    (max_le (by decide) grade) (pe.le.trans (le_max_right ..)) marks
  rw [pe] at count
  exact (Nat.mul_le_mul_left 39 (split.trans (Nat.add_le_add_left
    (count.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ wide) _)) _))).trans
      (scaled_cost pos grade v)

/-- Split by the first projection, then use the quotient on its complement.
The quotient divides the second projection even when the parents overlap. -/
theorem direct_count_scaled (F:P1.FamilyAt 179633 M Γ)
    (hi:M.overhead.toNat ≤ 33599) (sub:T ⊆ Γ)
    {A B:Finset Surface} {f g h:Equation}
    (a:JointProjection.Product A f) (b:JointProjection.Product B g)
    (c:JointProjection.Product (A ∪ B) h) (grade:h.natDegree ≤ 39)
    {v:ℕ} (small:v ≤ 10000)
    (fa:K1_14_4.seedDegree f ≤ v) (gb:K1_14_4.seedDegree g ≤ v)
    (cover: ∀ γ ∈ T,∃ q ∈ A ∪ B,Incident F q γ) :
    39*T.card ≤ h.natDegree * fullCost v ∧ h.natDegree ≤ f.natDegree + g.natDegree:=by
  obtain ⟨r,eq,dvd,_,degrees,sep⟩:=JointProjection.exclusive a b c
  obtain ⟨prim,seed⟩:=JointProjection.remainder b dvd
  let U:=T.filter (RootAt F f)
  have inside:U ⊆ T:=filter_subset _ _
  have off (γ:K) (mem:γ ∈ T \ U):RootAt F r γ:=by
    obtain ⟨mt,notU⟩:=mem_sdiff.mp mem
    obtain ⟨q,hq,seen⟩:=cover γ mt
    have hz: (h.map (graphEval (M.label γ))).eval (atX (F.scalar γ)) = 0:=by
      rw [eval_map]
      simpa only [jetAt,eval₂_C,coe_eval₂RingHom] using seen _ (c.vanishes hq)
    rw [eq,Polynomial.map_mul,eval_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (fun root => notU (mem_filter.mpr ⟨mt,root⟩))
  have left:=root_count F hi (inside.trans sub) a.primitive a.separable
    (by omega) small fa (fun _ mem => (mem_filter.mp mem).2)
  have right:=root_count F hi (T:=T \ U) (sdiff_subset.trans sub) prim sep
    (by omega) small (seed.trans gb) off
  have combined:=Nat.add_le_add right left
  rw [← Nat.mul_add,card_sdiff_add_card_eq_card inside,← Nat.add_mul,
    Nat.add_comm r.natDegree,degrees] at combined
  exact ⟨combined,degrees.symm.le.trans
    (Nat.add_le_add_left (natDegree_le_of_dvd dvd b.primitive.ne_zero) _)⟩

theorem direct_count (F:P1.FamilyAt 179633 M Γ)
    (hi:M.overhead.toNat ≤ 33599) (sub:T ⊆ Γ)
    {A B:Finset Surface} {f g h:Equation}
    (a:JointProjection.Product A f) (b:JointProjection.Product B g)
    (c:JointProjection.Product (A ∪ B) h) (grade:h.natDegree ≤ 39)
    {v:ℕ} (small:v ≤ 10000)
    (fa:K1_14_4.seedDegree f ≤ v) (gb:K1_14_4.seedDegree g ≤ v)
    (cover: ∀ γ ∈ T,∃ q ∈ A ∪ B,Incident F q γ) :
    T.card ≤ fullCost v:=by
  have combined:= (direct_count_scaled F hi sub a b c grade small fa gb cover).1
  have le:=combined.trans (Nat.mul_le_mul_right (fullCost v) grade)
  omega


open K1_14_2_2_2_1 (seedDegree seedDegree_le)
open Koala6978.NativeAffineShave (tightAffineFee price_floor_tight)

/-- Keep the full 179633 hits for the affine count. A masked mark may
belong to several parents, but this price is paid on a set of labels. -/
theorem affine_count (F:P1.FamilyAt 179633 M Γ) (sub:T ⊆ Γ)
    (hi:M.overhead.toNat ≤ 33599) {S:Finset Surface} {G:Pade.Row SeedField}
    {N:PadeNativeQuotient.Native G} (gp:G.primitive) (deg:G.graphDegree = 1)
    {v:ℕ} (seed:seedDegree N.poly ≤ v) (small:v < p)
    (owned:NativeAffineRows.Owned F T S N) :
    T.card ≤ tightAffineFee 179633 164670 v:=by
  have cap (j i:ℕ): (N.poly.coeff j).coeff i ∈
      MvPolynomial.restrictWeightAtMost (fun _ => 1) v:=by
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro d hd
    rw [← Finsupp.degree_eq_weight_one]
    exact (MvPolynomial.le_totalDegree hd).trans ((seedDegree_le ..).mp seed j i)
  exact price_floor_tight F sub N gp deg v cap small degreeCap
    (by change (131071:ℤ) + M.overhead ≤ (164670:ℤ); omega)
    (by decide) (by decide) (by decide) owned

theorem graph_count (F:P1.FamilyAt 179633 M Γ)
    (Crt:Part31.Chart F) (lo:2734 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 33599)
    (sub:T ⊆ Γ) {S:Finset Surface} (geo: ∀ q ∈ S,Parent q)
    (pass: ∀ q ∈ S,TerminalBanks.Pass Crt.crt (Part31.word M) hits terminal q)
    {f:Equation} (pr:ProjectedProduct S f) (big:40 ≤ f.natDegree)
    (width:K1_14_4.seedDegree f ≤ 10000)
    (cover: ∀ γ ∈ T,∃ q ∈ S,Incident F q γ) :
    T.card ≤ 40000000000000000:=by
  obtain ⟨b⟩:=split_upper Crt.crt (Part31.word M) lo hi geo pass pr big
  have strict:seedDegree b.N.poly < 45:=
    (Source.upper_tail_1 lo hi).exclude (Crt:=Crt.crt) (w:=Part31.word M)
      Source.upper_ok (by omega) b.N b.gp b.degree b.seen b.floor
      (fun q hq => geo q (mem_filter.mp hq).1)
      (fun q hq => pass q (mem_filter.mp hq).1)
  have seed:seedDegree b.N.poly ≤ 44:=Nat.le_of_lt_succ strict
  have divides:b.J ∣ f:=b.off.divides (fun q hq => pr.vanishes q (mem_filter.mp hq).1)
  have whole:JointProjection.Product S f:=Or.inl pr
  have wd:= (JointProjection.remainder whole divides).2.trans width
  let owners:=T.filter fun γ => ∃ q ∈ NearBook.owning b.N.poly S,Incident F q γ
  have left:owners ⊆ T:=filter_subset _ _
  have owned:NativeAffineRows.Owned F owners (NearBook.owning b.N.poly S) b.N:=by
    intro γ m
    obtain ⟨q,hq,seen⟩:= (mem_filter.mp m).2
    exact ⟨q,hq,(mem_filter.mp hq).2,seen⟩
  have other (γ:K) (m:γ ∈ T \ owners):RootAt F b.J γ:=by
    obtain ⟨mt,miss⟩:=mem_sdiff.mp m
    obtain ⟨q,hq,seen⟩:=cover γ mt
    have out:b.N.poly ∉ q.asIdeal:=fun hit =>
      miss (mem_filter.mpr ⟨mt,q,mem_filter.mpr ⟨hq,hit⟩,seen⟩)
    unfold RootAt
    rw [eval_map]
    simpa only [jetAt,eval₂_C,coe_eval₂RingHom] using
      seen _ (b.off.vanishes (mem_filter.mpr ⟨hq,out⟩))
  have price:=affine_count F (left.trans sub) hi b.gp b.degree seed (by decide) owned
  have fixed:owners.card ≤ 31197038391198922:=price.trans (by decide)
  have outside:=root_count F hi (T:=T \ owners) (sdiff_subset.trans sub)
    b.off.primitive b.off.separable (b.offCap.trans (by decide)) le_rfl wd other
  have amount:fullCost 10000 = 289094248829441482:=by decide
  have count:=outside.trans (Nat.mul_le_mul_right _ b.offCap)
  rw [one_mul,amount] at count
  have total:=card_sdiff_add_card_eq_card left
  omega

theorem terminal_count (F:P1.FamilyAt 179633 M Γ)
    (Crt:Part31.Chart F) (lo:2734 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 33599)
    (sub:T ⊆ Γ) (left right:Part31.Group) {A B:Finset Surface}
    (ls:Part31.Parents Crt.crt (Part31.word M) left.live A)
    (rs:Part31.Parents Crt.crt (Part31.word M) right.live B)
    (small:left.cap 1 + right.cap 1 ≤ 10000)
    (cover: ∀ γ ∈ T,∃ q ∈ A ∪ B,Incident F q γ) :
    T.card ≤ max (fullCost (max (left.cap 1) (right.cap 1))) 40000000000000000:=by
  have both:=ls.union rs
  have geo: ∀ q ∈ A ∪ B,Parent q:=fun q hq => (both.good q hq).1
  obtain ⟨h,whole⟩:=JointProjection.exists_product (A ∪ B) geo
  by_cases low:h.natDegree ≤ 39
  · obtain ⟨f,a⟩:=JointProjection.exists_product A (fun q hq => (ls.good q hq).1)
    obtain ⟨g,b⟩:=JointProjection.exists_product B (fun q hq => (rs.good q hq).1)
    obtain ⟨_,mL,acL,origL,_⟩:=ls.restrict (T:=A) (fun _ h => h) left.fits
    obtain ⟨_,mR,acR,origR,_⟩:=rs.restrict (T:=B) (fun _ h => h) right.fits
    have x:= (JointProjection.measures a _ acL origL).2.trans (mL 1)
    have y:= (JointProjection.measures b _ acR origR).2.trans (mR 1)
    apply le_trans _ (le_max_left _ _)
    exact direct_count F hi sub a b whole low (v:=max (left.cap 1) (right.cap 1))
      (by omega) (x.trans (le_max_left ..))
      (y.trans (le_max_right ..)) cover
  · obtain ⟨_,m,ac,orig,_⟩:=Part31.union_origins (left:=left) (right:=right)
      (U:=A ∪ B) ls rs (fun _ h => h)
    have wd:= (JointProjection.measures whole _ ac orig).2.trans ((m 1).trans small)
    rcases whole with pr | ⟨_,one⟩
    · exact (graph_count F Crt lo hi sub geo (fun q hq => (both.good q hq).2)
        pr (by omega) wd cover).trans (le_max_right ..)
    · rw [one,natDegree_one] at low
      omega


/-- The producer keeps the two balances separate until projecting the
successful parents. Only coordinate 1 enters the terminal charge. -/
def terminalFee (x y:ℕ):=max (fullCost (max x y)) 40000000000000000

theorem of_groups (F:P1.FamilyAt 179633 M Γ)
    (Crt:Part31.Chart F) (lo:2734 ≤ M.overhead.toNat) (hi:M.overhead.toNat ≤ 33599)
    (left right:Part31.Group) (old:Finset K) {budget:ℕ}
    (prepaid:old.card + dot left.prior (mass left.live) +
      dot right.prior (mass right.live) ≤ budget)
    (cover: ∀ γ ∈ Γ,γ ∈ old ∨ ∃ J ∈ left.live ∪ right.live,
      K1_14_2.OnJet J (M.label γ) (F.scalar γ))
    (small:left.cap 1 + right.cap 1 ≤ 10000) :
    Γ.card ≤ budget + left.extra + right.extra + terminalFee (left.cap 1) (right.cap 1):=by
  obtain ⟨paid,A,B,sub,pay,ls,rs,_,kept⟩:=
    Part31.paid_surfaces Crt hi left right old prepaid cover
  have tail: (Γ \ paid).card ≤ terminalFee (left.cap 1) (right.cap 1):=by
    refine terminal_count F Crt lo hi sdiff_subset left right ls rs small ?_
    intro γ mem
    obtain ⟨hit,free⟩:=mem_sdiff.mp mem
    obtain ⟨q,hq,onQ⟩:= (kept γ hit).resolve_left free
    exact ⟨q,hq,onQ.2⟩
  have sum:=card_sdiff_add_card_eq_card sub
  omega


end
end Koala6980.Rise09
