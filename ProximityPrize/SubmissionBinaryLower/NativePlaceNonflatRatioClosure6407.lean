import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407TerminalResultant B6401Params
open B6407NativeLabelAssembly B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2400000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem plane_agreement_count {D:KerD45Data} (S:KerD45Syzygy D) (n d:K[X])
    (dn:d≠0) (rep:planeValue S=planeMap n/planeMap d):
    (D.Az.card:ℤ)≤(d.natDegree:ℤ)+1048575+max 0 (spatialDegree (planeValue S)-1048575)+
      ((D.a0+D.a1:ℕ):ℤ)+(nativeHighMiss D n d).card:=by
  let diff:=d*D.P+n
  let low:=(Finset.univ:Finset I)\nativeHighSites D
  let highFits:=D.Az\low
  let good:=highFits\nativeHighMiss D n d
  have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=fun z=> pn
    ((IsFractionRing.injective K[X] E) (by simpa using z))
  have df:diff≠0:=by
    intro z
    have nForm:n=d*D.P:=by
      unfold diff at z
      exact (eq_neg_of_add_eq_zero_right z).trans (CharTwo.neg_eq _)
    have vForm:planeValue S=planeMap D.P:=by
      rw [rep,nForm,map_mul]
      field_simp [nz _ dn] <;> ring
    let δ:=S.p.comp (X^2)
    have δn:δ≠0:=fun e=> S.hp ((comp_X_sq_eq_zero_iff _).mp e)
    change planeMap S.R/planeMap δ=planeMap D.P at vForm
    have Ve:=(div_eq_iff (nz _ δn)).mp vForm
    apply S.UP_ne_zero
    change δ*D.P+S.R=0
    apply IsFractionRing.injective K[X] E
    rw [map_add,map_mul,map_zero,Ve]
    linear_combination CharTwo.two_eq_zero (R:=E)*planeMap δ*planeMap D.P
  have roots (i:I) (hi:i∈good):(X-C (BinaryIRSProfile.domain i))^1∣diff:=by
    obtain ⟨h,nMiss⟩:=Finset.mem_sdiff.mp hi
    obtain ⟨fit,notLow⟩:=Finset.mem_sdiff.mp h
    have high:i∈nativeHighSites D:=by
      by_contra h
      exact notLow (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    have matched:n.eval (BinaryIRSProfile.domain i)=D.y i*d.eval (BinaryIRSProfile.domain i):=by
      by_contra neu
      exact nMiss (Finset.mem_filter.mpr ⟨high,neu⟩)
    rw [pow_one]
    apply dvd_iff_isRoot.mpr
    change diff.eval (BinaryIRSProfile.domain i)=0
    unfold diff
    rw [eval_add,eval_mul,D.hagree i fit,matched,mul_comm (d.eval (BinaryIRSProfile.domain i)),CharTwo.add_self_eq_zero]
  have rootCount:=sum_ord_le_natDegree_of_dvd good BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
    diff df (fun _=> 1) roots
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at rootCount
  have lowFits:(D.Az ∩ low).card≤D.a0+D.a1:=by
    have sub:D.Az ∩ low ⊆ (D.Az.filter fun i=> D.k i=0) ∪
        (D.Az.filter fun i=> D.k i=1):=by
      intro i hi
      obtain ⟨hit,lo⟩:=Finset.mem_inter.mp hi
      have small:D.k i < 2:=by
        by_contra! h
        exact (Finset.mem_sdiff.mp lo).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp only [Finset.mem_union,Finset.mem_filter,hit,true_and]
      omega
    have card₀:(D.Az.filter fun i=> D.k i=0).card=D.a0:=by
      unfold KerD45Data.a0
      congr 1
    have card₁:(D.Az.filter fun i=> D.k i=1).card=D.a1:=by
      unfold KerD45Data.a1
      congr 1
    rw [← card₀, ← card₁]
    exact (Finset.card_le_card sub).trans (Finset.card_union_le
      (D.Az.filter fun i=> D.k i=0) (D.Az.filter fun i=> D.k i=1))
  have count₁:highFits.card+(D.Az ∩ low).card=D.Az.card:=
    Finset.card_sdiff_add_card_inter D.Az low
  have count₂:highFits.card≤ good.card+(nativeHighMiss D n d).card:=Finset.card_le_card_sdiff_add_card
  have vD:(n.natDegree:ℤ)≤(d.natDegree:ℤ)+1048575+max 0 (spatialDegree (planeValue S)-1048575):=by
    by_cases nn:n=0
    · rw [nn,natDegree_zero];omega
    have g:=congrArg spatialDegree rep
    rw [spatialDegree_div (nz _ nn) (nz _ dn),spatialDegree_algebraMap,spatialDegree_algebraMap] at g
    omega
  have p:=(natDegree_add_le (d*D.P) n)
  have e:=natDegree_mul_le (p:=d) (q:=D.P)
  have cap:=D.hPdeg
  change D.P.natDegree≤1048575 at cap
  change diff.natDegree≤ max (d*D.P).natDegree n.natDegree at p
  omega

private def p0Limit51 (p v:ℕ):ℤ:=
  (if 458000≤p then (37300 - ((min 4200 (3*(p-458000)/10):ℕ):ℤ) - (v:ℤ)/204) else 45800) - (v:ℤ)/3

private theorem p0LimitBound51 (p v:ℕ) (lo:429000≤p) (hi:p<477961) (cap:v≤66055)
    (plane:100*p+11*v≤47796000):
    p0Limit51 p v ≤ 614146 - (p:ℤ) - 2*v:=by
  unfold p0Limit51
  split <;> omega

private theorem p0LimitAnti51 (p r v:ℕ) (pr:p≤r):p0Limit51 r v≤p0Limit51 p v:=by
  have scaled:min 4200 (3*(p-458000)/10) ≤ min 4200 (3*(r-458000)/10):=
    min_le_min le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_left 3 (Nat.sub_le_sub_right pr _)))
  have ints:((min 4200 (3*(p-458000)/10):ℕ):ℤ) ≤ ((min 4200 (3*(r-458000)/10):ℕ):ℤ):=by
    exact_mod_cast scaled
  have nn:0≤(v:ℤ)/204:=by omega
  have cn:0≤((min 4200 (3*(r-458000)/10):ℕ):ℤ):=by positivity
  unfold p0Limit51
  split_ifs <;> first | linarith only [ints,nn,cn] | omega

/-- The genuine nonflat zero-P₀ ratio would make the native witness equal
the plane on too many original sites, contradicting nonescape. -/
theorem native_zero_P0_nonflat_ratio_impossible {D:KerD45Data} (S:KerD45Syzygy D)
    (p0:S.P0=0) (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<477961)
    (gap:B6401FactorBound.G_val D.W_F D.k D.Az < 64601) (strong:429000≤D.W_F+1-5242875+2*(D.n0+D.n1)→B6401FactorBound.G_val D.W_F D.k D.Az < ((if 458000≤D.W_F+1-5242875+2*(D.n0+D.n1) then (37300 - ((min 4200 (3*((D.W_F+1-5242875+2*(D.n0+D.n1))-458000)/10):ℕ):ℤ) - (D.n3:ℤ)/204) else 45800) - (D.n3:ℤ)/3)) (cap3:D.n3≤66055)
    (plane:100*(D.W_F+1-5242875+2*(D.n0+D.n1))+11*D.n3≤47796000) (few:D.Az.card≤1483004)
    (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (ratioRoot:E) (ratio:ratioRoot^2=planeMap q/rationalOdd (nativeBetaCoefficient D))
    (nonflat:rationalDerivative ratioRoot≠0) (small: ∀ i,D.k i≤3):False:=by
  have On:rationalOdd (nativeBetaCoefficient D)≠0:=by
    intro z
    rw [z,div_zero] at ratio
    have h:=sq_eq_zero_iff.mp ratio
    apply nonflat
    rw [h]
    exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
  have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<477961:=by omega
  obtain ⟨data⟩:=native_nonflat_ratio_data S p0 bn width74 q r qn q2 r2 On ratioRoot ratio nonflat
  obtain ⟨n,d,dn,cop,rep⟩:=common_fraction_representation (planeValue S)
  have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=fun z=> pn
    ((IsFractionRing.injective K[X] E) (by simpa using z))
  have mn:Ndom≠0:=fun z=> by have h:=locator_degree;rw [z,natDegree_zero] at h;omega
  have centre:=native_zero_P0_centre S p0 (planeMap q) (planeMap r) (planeMap Ndom) (nz _ mn)
    (by rw [←map_pow,q2]) (by rw [←map_pow,r2])
  have cost:=native_nonflat_plane_cost S q data bn qn p r n d dn cop rep p2 q2 r2 centre small
  have count:=plane_agreement_count S n d dn rep
  have fit:=D.hAz_card
  change 1478741≤ D.Az.card at fit
  have lo:=D.hWF_lo
  change 5242875≤ D.W_F+1 at lo
  change D.W_F+1-5242875+2*(D.n0+D.n1)<477961 at width
  rw [gap_native] at gap strong
  have sum:=D.a_sum_eq_card
  obtain ⟨a0,a1,_,a3⟩:=D.a_le_n
  have low:429000≤D.W_F+1-5242875+2*(D.n0+D.n1):=by omega
  have bound:=lt_of_lt_of_le (strong low) (p0LimitBound51 _ _ low width cap3 plane)
  clear strong
  omega

theorem native_zero_P0_square_or_flat_beta {D:KerD45Data} (S:KerD45Syzygy D)
    (p0:S.P0=0) (bn:D.gj 1≠0)
    (high:FourthForm47 D)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<477961)
    (gap:B6401FactorBound.G_val D.W_F D.k D.Az < 64601) (strong:429000≤D.W_F+1-5242875+2*(D.n0+D.n1)→B6401FactorBound.G_val D.W_F D.k D.Az < ((if 458000≤D.W_F+1-5242875+2*(D.n0+D.n1) then (37300 - ((min 4200 (3*((D.W_F+1-5242875+2*(D.n0+D.n1))-458000)/10):ℕ):ℤ) - (D.n3:ℤ)/204) else 45800) - (D.n3:ℤ)/3)) (cap3:D.n3≤66055)
    (plane:100*(D.W_F+1-5242875+2*(D.n0+D.n1))+11*D.n3≤47796000) (few:D.Az.card≤1483004)
    (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (small: ∀ i,D.k i≤3):(∃ u:E,nativeBetaCoefficient D=u^2)∨Nonempty (NativeFlatBetaData S p q r):=by
  have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<477961:=by omega
  rcases native_zero_P0_beta_trichotomy S p0 bn high width74 p q r p2 q2 r2 with sq|⟨L,eq,nf⟩|data
  · exact Or.inl sq
  · exact (native_zero_P0_nonflat_ratio_impossible S p0 bn width gap strong cap3 plane few p q r qn p2 q2 r2 L eq nf small).elim
  · exact Or.inr data

theorem low_representative_square_or_flat_beta {u₀ u₁:I→ K} {seedPower:ℕ} {f:Model u₀ u₁ seedPower}
    {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
    (low:LowRepresentative native) (geometry:B6407SmallGateOrdinary.Geometry f)
    (plane6410:f.WF - 5242874+2*(B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1) < 477961)
    (gap:B6401FactorBound.G_val f.WF f.k Az < 64601) (window:ResidualWindow f)
    (gap49:429000≤f.WF - 5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
      B6401FactorBound.G_val f.WF f.k Az < ((if 458000≤f.WF - 5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (37300 - ((min 4200 (3*((f.WF - 5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-458000)/10):ℕ):ℤ) - (B6407GateOrdinary.count f.k 3:ℤ)/204) else 45800) - (B6407GateOrdinary.count f.k 3:ℤ)/3))
    (S:KerD45Syzygy native.D) (p0:S.P0=0) (bn:native.D.gj 1≠0):
    let D:=native.D
    ∃ p q r:K[X],q≠0∧p^2=(D.gj 2*D.gj 0).derivative ∧
      q^2=(D.gj 2*D.gj 1).derivative∧r^2=(D.gj 1*D.gj 0).derivative ∧
      ((∃ u:E,nativeBetaCoefficient D=u^2)∨Nonempty (NativeFlatBetaData S p q r)):=by
  obtain ⟨high,width74⟩:=native_representative_beta_gates native low geometry
  have width:native.D.W_F+1-5*wY+2*(native.D.n0+native.D.n1)<477961:=by
    have tight:=geometry.plane6408
    have cap (i:I):f.k i≤3:=native.orders ▸ low.orderCap i
    have hs:=B6407GateOrdinary.same_counts native cap
    rw [native.weight,hs.1,hs.2.1]
    norm_num [wY]
    omega
  have plane:100*(native.D.W_F+1-5242875+2*(native.D.n0+native.D.n1))+11*native.D.n3≤47796000:=by
    have tight:=geometry.plane52
    have cap (i:I):f.k i≤3:=native.orders ▸ low.orderCap i
    have hs:=B6407GateOrdinary.same_counts native cap
    rw [native.weight,hs.1,hs.2.1,hs.2.2.2]
    omega
  have cap3:native.D.n3≤66055:=by
    have cap (i:I):f.k i≤3:=native.orders ▸ low.orderCap i
    rw [(B6407GateOrdinary.same_counts native cap).2.2.2]
    have hc:=window.charge
    unfold B6407LabelAlphabet.charge B6407LabelAlphabet.forced at hc
    unfold B6407GateOrdinary.count
    omega
  have gapD:B6401FactorBound.G_val native.D.W_F native.D.k native.D.Az < 64601:=by
    rw [native.weight,native.orders,native.fitSet]
    exact gap
  have strong:429000≤native.D.W_F+1-5242875+2*(native.D.n0+native.D.n1) →
      B6401FactorBound.G_val native.D.W_F native.D.k native.D.Az < ((if 458000≤native.D.W_F+1-5242875+2*(native.D.n0+native.D.n1) then (37300 - ((min 4200 (3*((native.D.W_F+1-5242875+2*(native.D.n0+native.D.n1))-458000)/10):ℕ):ℤ) - (native.D.n3:ℤ)/204) else 45800) - (native.D.n3:ℤ)/3):=by
    have cap (i:I):f.k i≤3:=native.orders ▸ low.orderCap i
    have hs:=B6407GateOrdinary.same_counts native cap
    rw [native.weight,native.orders,native.fitSet,hs.1,hs.2.1,hs.2.2.2]
    intro h
    have pr:f.WF+1-5242875+2*(B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1) ≤
        f.WF - 5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1:=by omega
    exact lt_of_lt_of_le (gap49 (h.trans pr)) (p0LimitAnti51 _ _ _ pr)
  obtain ⟨p,q,r,qn,p2,q2,r2⟩:=native_wronskian_square_roots bn width74
  exact ⟨p,q,r,qn,p2,q2,r2,native_zero_P0_square_or_flat_beta S p0 bn high width gapD strong cap3 plane low.shell p q r qn p2 q2 r2 low.orderCap⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
