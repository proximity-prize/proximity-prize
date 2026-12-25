import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432

section Batch68PackOfFourthVAB47
set_option linter.all false

section UnitAbSpread60
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
section
attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S) {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
include f
omit f in
/-- Once the two products involving K0 are known, every reduced pole
    away from the evaluation set must be a zero of C0 or E. -/
private theorem poleSupport65 {K₀:Type*} [Field K₀] [CharP K₀ 2]
    (a E H J M c:K₀[X]) (μ:K₀) (an:a≠0)
    (hc:a∣H*c) (sq:C μ*a*E=H^2+M*J^2) (js:J^2=(a*E).derivative) :
    denominator a∣M*c*E:=by
 have dv:a∣M*J^2*c:=by
  rw[show M*J^2=C μ*a*E-H^2 by rw[sq,add_sub_cancel_left],sub_mul,pow_two,mul_assoc H H]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_right hc _)
 rw[js,derivative_mul] at dv
 have dn:a∣a.derivative*(M*c*E):=by
  rw[show a.derivative*(M*c*E)=M*(a.derivative*E+a*E.derivative)*c-a*(M*c*E.derivative) by ring]
  exact dvd_sub dv (dvd_mul_right _ _)
 obtain ⟨r,hr⟩:=dn
 obtain ⟨_,rel⟩:=denominator_nonzero_and_relation a an
 apply (reduced_coprime a an).dvd_of_dvd_mul_left
 refine ⟨r,?_⟩
 apply mul_left_cancel₀ an
 linear_combination denominator a*hr-(M*c*E)*rel

private theorem poleBound65 (i:K →+* F)
    (dv:denominator (D.gj 2)∣Ndom*f.C0*f.E):
    (denominator (D.gj 2)).natDegree≤
      (tags47 D).card+(loc (low D)).natDegree+f.C0.natDegree+f.E.natDegree:=by
 let a:=D.gj 2
 let b:=denominator a
 have bn:b≠0:=(denominator_nonzero_and_relation a D.g2_ne_zero).1
 have ba:b∣a:=by
  obtain ⟨g,_,_,hg⟩:=denominator_factor a D.g2_ne_zero
  exact ⟨g,by rw[mul_comm];exact hg.symm⟩
 let s:=(b.map i).roots.toFinset
 have localBound (x:F) (_:x∈s) :
    v4 i x b ≤ (if x∈marked47 i D then 1 else 0:ℤ) + v4 i x (loc (low D)) +
      v4 i x f.C0 + v4 i x f.E:=by
  have bl:=vdvd i x (mul_ne_zero (mul_ne_zero ndomN f.cn) f.en) dv
  rw[vmul i x (mul_ne_zero ndomN f.cn) f.en,vmul i x ndomN f.cn] at bl
  have ap:=vdvd i x D.g2_ne_zero ba
  have np:=vnode i x
  have el:=vnn i x f.E
  have cl:=vnn i x f.C0
  have ll:=vnn i x (loc (low D))
  change v4 i x b≤_ at bl ap
  split
  ·omega
  ·rename_i miss
   by_contra! high
   exact miss (marked_site i x (by omega) (by omega) (by omega))
 have ms:(∑ x∈s,(if x∈marked47 i D then 1 else 0:ℤ))≤(tags47 D).card:=by
  rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have ss:(s.filter fun x=> x∈marked47 i D) ⊆ marked47 i D:=fun _ hx=> (Finset.mem_filter.mp hx).2
  have sc:=Finset.card_le_card ss
  have mc:(marked47 i D).card≤(tags47 D).card:=Finset.card_image_le
  omega
 have h:=Finset.sum_le_sum localBound
 simp only [Finset.sum_add_distrib,vFull i b s (Finset.Subset.refl _)] at h
 have l:=vSum i (loc (low D)) s
 have c:=vSum i f.C0 s
 have e:=vSum i f.E s
 change b.natDegree≤_
 omega

omit f in
private theorem charge65 {t l v d u T e c s τ:ℤ}
  (cap:Caps t l v d u T e)
  (cd:c+d+2*u+T+5≤2*t+2*l)
  (bound:τ≤s+l+c+e)
  (small:9589*t+12849*l+1114*s≤3136870000+10611*v)
  (unpaid:1000000*t+1208279*l-1107703*v-74453*τ+33295*(s-v)<289811000000):False:=by
 rcases cap with ⟨_,l0,v0,_,_,_,hi,_,syz,raw⟩
 linarith only [l0,v0,hi,syz,raw,cd,bound,small,unpaid]

theorem endContradiction65 (i:K →+* F)
    (small:9589*cost D+12849*(D.n0+D.n1)+1114*(tags47 D).card≤3136870000+10611*D.n3)
    (unpaid:1000000*(cost D:ℤ)+1208279*((D.n0:ℤ)+D.n1)-1107703*D.n3-
      74453*((denominator (D.gj 2)).natDegree:ℤ)+33295*(((tags47 D).card:ℤ)-D.n3)<289811000000)
    (nz:f.C0.derivative≠0):False:=by
 have hc:D.gj 2 ∣ f.H*f.C0:=by
  refine ⟨loc (off S)^2*f.Δ*loc (low D)*f.B*f.C0.derivative,?_⟩
  apply mul_left_cancel₀ f.γn
  rw[←mul_assoc (C f.γ) f.H,f.HK nz,←f.dd]
  linear_combination (loc (off S))^2*f.Δ*(f.KC nz)
 have dv:=poleSupport65 _ _ _ _ _ _ _ D.g2_ne_zero hc f.Hsq f.js
 have upper:=f.poleBound65 i dv
 have cd:=f.cd
 have l:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 apply charge65 (c:=(f.C0.natDegree:ℤ)) (s:=((tags47 D).card:ℤ))
   (τ:=((denominator (D.gj 2)).natDegree:ℤ)) f.cap
 ·exact_mod_cast cd
 ·exact_mod_cast upper
 ·rw[l];exact_mod_cast small
 ·rw[l];push_cast;exact unpaid
end Twin
end
section
open B6407NativeLabelAssembly
theorem tags_small {u₀ u₁:I→ K} {q:ℕ} {f:B6402HardFactor.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3) (charge:B6407LabelAlphabet.charge f<255600):
  (tags47 d.D).card≤255599:=by
 have sub:tags47 d.D ⊆ B6407LabelAlphabet.exceptions f ∪ B6407LabelAlphabet.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((slope_fibre_zero_iff_of_positive (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,native_middle_root_of_high_site (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 unfold B6407LabelAlphabet.charge at charge
 omega
theorem middle_zero_op (D:KerD45Data) (κ:K[X]) (mid:D.gj 1=0)
  (sh:cost D+2*(D.n0+D.n1)<510261)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0):
  op (D.gj 2) κ (Ndom*D.gj 0)=0:=by
 by_contra hn
 let T:=nativeHighSites D
 have dv (i:I) (hi:i∈T):(X-C (BinaryIRSProfile.domain i))^4 ∣
   op (D.gj 2) κ (Ndom*D.gj 0):=by
  have d:2≤ D.k i:=(Finset.mem_filter.mp hi).2
  have h:=op_local_dvd (D.gj 2) (D.gj 1) (D.gj 0) 1 (C (D.y i)) Ndom κ mh
   (by simp) (BinaryIRSProfile.domain i) (D.y i) (locator_root i) (by simp)
   (by simp[mid]) ((pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans (recv47 D i))
  simpa [mid] using h
 have low:=sum_ord_le_natDegree_of_dvd T BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective _ hn (fun _=> 4) dv
 simp only[Finset.sum_const,smul_eq_mul,T,nativeHighSites_card] at low
 have ub:=op_degree (D.gj 2) κ (Ndom*D.gj 0) (cost D) (2097152+(D.gj 0).natDegree)
  (degABC D).1 kd (by exact natDegree_mul_le.trans (by rw[locator_degree]))
 have c:=(degABC D).2.2
 have card:=D.n_sum_eq_N
 have few:=D.n3_2nt_le
 norm_num[wY,N] at c card few
 unfold cost at *
 norm_num[wY] at *
 omega
theorem middle_zero_opSite (S:KerD45Syzygy D) (κ:K[X]) (mid:D.gj 1=0)
  (sh:cost D+2*(D.n0+D.n1)<510261)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0):
  OpSite S κ=0:=by
 unfold OpSite
 rw[mid,zero_mul,zero_add,←mul_assoc,mul_comm (Ndom*D.gj 0),
  op_mul_flat _ _ _ _ (derivative_square _) (by rw[hasse2_square,derivative_comp_square];simp),
  middle_zero_op D κ mid sh mh kd,mul_zero]
theorem op_zero_p0 (cross:ShortCross64 D) (S:KerD45Syzygy D) (p0:S.P0=0) (κ:K[X])
  (sh:1000*cost D+1286*(D.n0+D.n1)≤312258000+1210*D.n3)
  (sh63:1000*cost D+1274*(D.n0+D.n1)≤312583000+1186*D.n3)
  (plane:cost D+2*(D.n0+D.n1)<510261) (small:2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1)→952*cost D+1268*(D.n0+D.n1)+86*(tags47 D).card≤306399000+1095*D.n3)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0):
  OpSite S κ=0:=by
 by_cases mid:D.gj 1=0
 ·exact middle_zero_opSite S κ mid plane mh kd
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=native_wronskian_square_roots mid plane
 by_contra h
 obtain ⟨f⟩:=frame47 S p q r κ p0 p2 q2 r2 sh sh63 mh kd h
 have fn:f.q≠0:=by
  intro z
  apply native_middle_wronskian_nonzero mid plane
  rw[←f.q2,z,zero_pow (by decide)]
 obtain ⟨a⟩:=f.panel_nonzero cross mid fn
 apply a.noPanel (algebraMap K (AlgebraicClosure K))
 apply small
 have xs:=f.cap.syz
 have high:=f.cap.high
 have raw:=f.cap.raw
 rw[loc_deg,low_card] at xs raw
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6407NativeLabelAssembly
open B6407GateOrdinary (count)
attribute [local irreducible] Ndom
section
theorem Twin.deriv_zero {S:KerD45Syzygy D} (f:Twin S) (small:9589*cost D+12849*(D.n0+D.n1)+1114*(tags47 D).card≤3136870000+10611*D.n3)
  (unpaid:1000000*(cost D:ℤ)+1208279*((D.n0:ℤ)+D.n1)-1107703*D.n3-
      74453*((denominator (D.gj 2)).natDegree:ℤ)+33295*(((tags47 D).card:ℤ)-D.n3)<289811000000):
  f.C0.derivative=0:=by
 by_contra nz
 exact f.endContradiction65 (algebraMap K (AlgebraicClosure K)) small unpaid nz
theorem form47 (D:KerD45Data) (cross:ShortCross64 D)
  (sh:1000*cost D+1286*(D.n0+D.n1)≤312258000+1210*D.n3)
  (sh63:1000*cost D+1274*(D.n0+D.n1)≤312583000+1186*D.n3)
  (plane:cost D+2*(D.n0+D.n1)<510261) (small:2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1)→952*cost D+1268*(D.n0+D.n1)+86*(tags47 D).card≤306399000+1095*D.n3):
  FourthForm47 D:=by
 intro S
 by_cases gate:FourthGate47 S
 ·exact Or.inl gate
 obtain ⟨κ,kd,mh⟩:=locator_operator_coefficient
 have pass:OpSite S κ=0→FourthGate47 S:=fun h=> ⟨κ,kd,mh,h⟩
 by_cases p0:S.P0=0
 ·exact Or.inl (pass (op_zero_p0 cross S p0 κ sh sh63 plane small mh kd))
 by_cases mid:D.gj 1=0
 ·exact Or.inl (pass (middle_zero_opSite S κ mid plane mh kd))
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=native_wronskian_square_roots mid plane
 by_cases hn:OpSite S κ=0
 ·exact Or.inl (pass hn)
 obtain ⟨f⟩:=twin47 S p q r κ p0 p2 q2 r2 mid qn sh sh63 mh kd hn
 refine Or.inr ⟨p0,?_,mid,gate⟩
 intro sq
 unfold FourthSquare47 at sq
 have coeff:C (Ndom.coeff 1)=C f.μ:=locator_structure.1.symm.trans f.md
 rw[coeff,←f.q2] at sq
 have eq:(f.q*loc (low D))^2=C f.μ*D.gj 2*f.m:=by
  apply mul_left_cancel₀ ndomN
  linear_combination -(loc (low D))^2*sq+C f.μ*D.gj 2*f.mm
 have kill:Ndom*f.g^2=0:=by linear_combination eq-f.qq
 exact mul_ne_zero ndomN (pow_ne_zero _ f.gn) kill
open B6407H16Total (exceptionalCount)
open B6407MixedTotal (regular)
theorem tags_tight48 {u₀ u₁:I→ K} {q:ℕ} {f:B6402HardFactor.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3):
  (tags47 d.D).card≤ exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ B6407LabelAlphabet.exceptions f ∪ B6407LabelAlphabet.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((slope_fibre_zero_iff_of_positive (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,native_middle_root_of_high_site (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (B6407LabelFibre.exceptional f)
 have e:B.filter (B6407LabelFibre.exceptional f)=B6407LabelAlphabet.exceptions f:=by
  unfold B B6407LabelAlphabet.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ B6407LabelFibre.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card≤(B6407LabelAlphabet.exceptions f).card+count f.k 3 at this
 omega
theorem native47 {u₀ u₁:I→ K} {q:ℕ} {f:B6402HardFactor.Model u₀ u₁ q}
  (charge:B6407LabelAlphabet.charge f<255600)
  (short:1000*(f.WF-5242874)+1286*(2*count f.k 0+count f.k 1)≤312258000+1210*count f.k 3)
  (short63:1000*(f.WF-5242874)+1274*(2*count f.k 0+count f.k 1)≤312583000+1186*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤510260)
  (save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   952*(f.WF-5242874)+1268*(count f.k 0+count f.k 1)+86*(exceptionalCount f+count f.k 3)≤306399000+1095*count f.k 3)
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3) (cross:ShortCross64 d.D):FourthForm47 d.D:=by
 have hc: ∀i,f.k i≤3:=fun i=> d.orders ▸ cap i
 have hs:=B6407GateOrdinary.same_counts d hc
 refine form47 _ cross ?_ ?_ ?_ ?_
 ·rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
  norm_num[wY];omega
 ·rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
  norm_num[wY];omega
 ·rw[cost,d.weight,hs.1,hs.2.1]
  norm_num[wY];omega
 ·intro j
  have tg:=tags_tight48 d cap
  rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2] at j
  norm_num[wY] at j
  specialize save (by omega)
  rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
  norm_num[wY];omega
end
namespace Twin
variable {S:KerD45Syzygy D}
theorem shift60 (f:Twin S) (y:K):
  op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (highPlaneSites S)^4*f.E:=by
 obtain ⟨Δ,hd⟩:=(derivative_eq_zero_iff_sq _).mp
  (show (delta S).derivative=0 from derivative_comp_square _)
 have dd:Δ^2=delta S:=hd.symm
 rw[←f.oe]
 unfold OpSite
 change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*Ndom) by
      rw[add_pow_char _ _ 2,←dd]
      linear_combination Ndom*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_aM _ _ _ f.mh,mul_zero,add_zero]
variable {F:Type*} [Field F] [CharP F 2] (f:Twin S) (i:K →+* F) (x:F)
theorem valuation60:
 v4 i x (D.gj 2)-v4 i x (D.gj 2)%2≤v4 i x f.E:=by
 have n:=vnode i x
 have hs:=vsplit i x S
 have nl:=vnn i x (loc (low D))
 have no:=vnn i x (loc (off S))
 have nn:=vnn i x f.E
 suffices b:2*v4 i x (D.gj 2)-2≤v4 i x f.E by omega
 by_cases high:0<v4 i x (loc (highPlaneSites S))
 ·obtain ⟨j,hj,hx⟩:=vloc i x high
  obtain ⟨mem,jk⟩:=Finset.mem_filter.mp hj
  have val:=in_plane_value S mem
  have rr:At4 i x (S.R+delta S*C (D.y j)) 1:=by
   intro nz
   have pos:0<v4 i x (S.R+delta S*C (D.y j)):=by
    apply (vroot i x nz).mpr
    rw[hx,veval,eval_add,eval_mul,eval_C,val]
    simp[delta,CharTwo.add_self_eq_zero]
   omega
  let ℓ:=X-C (BinaryIRSProfile.domain j)
  have ln:ℓ≠0:=X_sub_C_ne_zero _
  have lt:0<v4 i x ℓ:=by
   apply (vroot i x ln).mpr
   rw[hx,veval];simp[ℓ]
  have div (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
   intro gn
   have h:=vdvd i x gn d
   rw[vpow i x ln] at h
   exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans h
  have aa:=div 3 _ ((pow_dvd_pow _ (by omega:3≤2*D.k j-1)).trans (recv47 D j))
  have bb:=div 1 _ ((pow_dvd_pow _ (by omega:1≤2*D.k j-3)).trans
    (B6407HighThreeProfile.native_middle_contact (D:=D) j))
  let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
  have he:op (D.gj 2) f.κ J=loc (highPlaneSites S)^4*f.E:=f.shift60 (D.y j)
  have hn:op (D.gj 2) f.κ J≠0:=by rw[he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en
  have jn:J≠0:=by intro z;simp[z,op] at hn
  have jv:At4 i x J 4:=by
   have a1:=bb.mul (rr.pow 2)
   have b1:=aa.mul ((a40 i x (delta S)).pow 2)
   norm_num at a1 b1
   exact ((a4 i x Ndom).mul (a1.add b1)).weaken (by omega)
  have j4:=jv jn
  have ov:=vop i x (D.gj 2) f.κ J hn
  rw[he,vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at ov
  norm_num at ov
  omega
 have nz:=mul_ne_zero (pow_ne_zero 4 (loc_nonzero (highPlaneSites S))) f.en
 have hd:OpSite S f.κ≠0:=f.oe ▸ nz
 let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have ho:2*v4 i x (D.gj 2)-2+v4 i x J≤v4 i x (OpSite S f.κ):=vop i x (D.gj 2) f.κ J hd
 have:=vnn i x J
 rw[f.oe,vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at ho
 norm_num at ho
 omega
include f in
theorem even60:
 (cost D:ℤ)-(denominator (D.gj 2)).natDegree+2097166+8*(D.n3:ℤ)≤
  7*cost D+8*((D.n0:ℤ)+D.n1):=by
 let j:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map j).roots.toFinset
 have odd:=reduced_leading_degree_eq_odd_sum j (D.gj 2) D.g2_ne_zero M Finset.Subset.rfl
 have val:(∑x∈M,v4 j x (D.gj 2)%2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  rw[odd,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have h:=(Finset.sum_le_sum (s:=M) (fun x _=>f.valuation60 j x)).trans (vSum j f.E M)
 rw[Finset.sum_sub_distrib,val,vFull j _ M Finset.Subset.rfl] at h
 have bd:=(degABC D).1
 have b:=f.slack
 have d:=f.cap.syz
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega

/-- At a triple site the even part of the leading order survives the
three compulsory zeros.  In the order-two case remove a common square
before applying the fourth-power invariance of the operator. -/
private theorem order_two67 {a κ J g:K[X]} (ag:g^2∣a) (jg:g^6∣J):
    g^10∣op a κ J:=by
 obtain ⟨u,rfl⟩:=ag
 obtain ⟨w,rfl⟩:=jg
 rw[show g^6*w=g^2*(g^4*w) by ring, B6407ZeroMiddle.op_common_factor,
    op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _)]
 exact ⟨op u κ w,by ring⟩

private theorem pull_order67 {p:K[X]} (pn:p≠0) (y:K) (hy:x=i y)
    (m:ℕ) (hm:(m:ℤ)≤v4 i x p): (X-C y)^m∣p:=by
 apply (le_rootMultiplicity_iff pn).mp
 rw[eq_rootMultiplicity_map i.injective,←hy]
 unfold v4 mult at hm
 exact Int.ofNat_le.mp hm

theorem joined67:
 v4 i x (D.gj 2)-v4 i x (D.gj 2)%2+3*v4 i x (loc (Frame.triple49 D))≤v4 i x f.E:=by
 by_cases hit:0<v4 i x (loc (Frame.triple49 D))
 case neg => have h:=f.valuation60 i x;omega
 obtain ⟨vn,vt⟩:=Frame.vtriple49 i x hit
 have te:=f.tE60 i x hit
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 obtain ⟨r,c,b,a⟩:=Frame.shiftCore52 (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ J=loc (highPlaneSites S)^4*f.E:=f.shift60 (D.y j)
 have hn:op (D.gj 2) f.κ J≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en
 have jn:J≠0:=by intro z;simp[z,op] at hn
 have va:=vnn i x (loc (low D))
 have vb:=vnn i x (loc (off S))
 have vc:=vnn i x (loc (highPlaneSites S))
 have vs:=vsplit i x S
 have vj:4+2*v4 i x (loc (highPlaneSites S))≤v4 i x J:=by
  have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have c2:=c.mul ((a40 i x (delta S)).pow 2)
  have hv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
  unfold J
  norm_num at hv
  omega
 have vo:=vop i x (D.gj 2) f.κ J hn
 have eq:=congrArg (v4 i x) he
 rw[vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at eq
 norm_num at eq
 by_cases special:v4 i x (D.gj 2)=2∧v4 i x (loc (highPlaneSites S))=1
 case neg => omega
 let g:=X-C (BinaryIRSProfile.domain j)
 have gn:g≠0:=X_sub_C_ne_zero _
 have gt:0<v4 i x g:=by
  apply (vroot i x gn).mpr
  rw[hx,veval];simp[g]
 have dv:g^10∣op (D.gj 2) f.κ J:=order_two67
  (pull_order67 i x D.g2_ne_zero _ hx 2 (by omega))
  (pull_order67 i x jn _ hx 6 (by omega))
 have w:=vdvd i x hn dv
 rw[vpow i x gn] at w
 norm_num at w
 omega

include f in
theorem even67:
 (cost D:ℤ)-(denominator (D.gj 2)).natDegree+2097166+11*(D.n3:ℤ)≤
  7*cost D+8*((D.n0:ℤ)+D.n1):=by
 let j:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map j).roots.toFinset ∪ ((loc (Frame.triple49 D)).map j).roots.toFinset
 have odd:=reduced_leading_degree_eq_odd_sum j (D.gj 2) D.g2_ne_zero M Finset.subset_union_left
 have val:(∑x∈M,v4 j x (D.gj 2)%2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  rw[odd,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have h:=(Finset.sum_le_sum (s:=M) (fun x _=>f.joined67 j x)).trans (vSum j f.E M)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,val,vFull j _ M Finset.subset_union_left,
    ← Finset.mul_sum,vFull j _ M Finset.subset_union_right,Frame.triple_degree49] at h
 have bd:=(degABC D).1
 have b:=f.slack
 have d:=f.cap.syz
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
end Twin
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitAbSpread60

section UnitGroupOfFourthMatrixJets47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 850000
noncomputable def zc47 (q:ℕ) (z:K):K[X]:=C (z^q)^2
noncomputable def cubic47 (x a b c d:K[X]):K[X]:=a+x*b+x^2*c+x^3*d
theorem zc47_unit {q:ℕ} (hq:q=1∨q=2) {y z:K} (h:y≠z):
  IsUnit (zc47 q y-zc47 q z):=by
 rw[zc47,zc47,← map_pow,← map_pow,← map_sub,isUnit_C,isUnit_iff_ne_zero,sub_ne_zero]
 intro eq
 have e:y^q=z^q:=frobenius_inj K 2 (by simpa only [frobenius_def] using eq)
 rcases hq with rfl|rfl
 ·exact h (by simpa only [pow_one] using e)
 exact h (frobenius_inj K 2 (by simpa only [frobenius_def] using e))
theorem zc47_const (q:ℕ) (z:K):zc47 q z=C ((z^q)^2):=(map_pow _ _ _).symm
theorem zc47_deg (q:ℕ) (z:K):(zc47 q z).natDegree=0:=by
 rw[zc47_const,natDegree_C]
theorem cubic47_closed {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  (P:K[X]→ Prop) (sub: ∀{u v},P u→P v→P (u-v))
  (mul: ∀(x:K[X]) {u},x.natDegree=0→P u→P (x*u))
  (cancel: ∀ {x u},IsUnit x→P (x*u)→P u)
  {a b c d:K[X]} (f: ∀ z∈S,P (cubic47 (zc47 q z) a b c d)):
  P a∧P b∧P c∧P d:=by
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have f2: ∀ z∈S.erase i,P (b+zc47 q i*c+(zc47 q i)^2*d+
   zc47 q z*(c+zc47 q i*d)+(zc47 q z)^2*d):=by
  intro z hz
  obtain ⟨n,m⟩:=Finset.mem_erase.mp hz
  apply cancel (zc47_unit hq n)
  convert sub (f z m) (f i hi) using 1
  unfold cubic47
  ring
 have h2:=Finset.card_erase_of_mem hi
 obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have f1: ∀ z∈(S.erase i).erase j,P (c+zc47 q i*d+zc47 q j*d+zc47 q z*d):=by
  intro z hz
  obtain ⟨n,m⟩:=Finset.mem_erase.mp hz
  apply cancel (zc47_unit hq n)
  convert sub (f2 z m) (f2 j hj) using 1
  ring
 have h1:=Finset.card_erase_of_mem hj
 obtain ⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase j).card)
 have h0:=Finset.card_erase_of_mem hk
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<(((S.erase i).erase j).erase k).card)
 obtain ⟨n,m⟩:=Finset.mem_erase.mp hl
 have hd:P d:=by
  apply cancel (zc47_unit hq n)
  convert sub (f1 l m) (f1 k hk) using 1
  ring
 have dp: ∀ z,P (zc47 q z*d):=fun z=> mul _ (zc47_deg q z) hd
 have hc:P c:=by
  convert sub (sub (sub (f1 k hk) (dp k)) (dp j)) (dp i) using 1
  ring
 have hb:P b:=by
  convert sub (sub (sub (sub (sub (f2 j hj) (mul _ (zc47_deg q j) (dp j)))
   (mul _ (zc47_deg q j) (dp i))) (mul _ (zc47_deg q j) hc))
   (mul _ (zc47_deg q i) (dp i))) (mul _ (zc47_deg q i) hc) using 1
  ring
 refine ⟨?_,hb,hc,hd⟩
 convert sub (sub (sub (f i hi) (mul _ (zc47_deg q i) hb))
  (mul _ (zc47_deg q i) (mul _ (zc47_deg q i) hc)))
  (mul _ (zc47_deg q i) (mul _ (zc47_deg q i) (dp i))) using 1
 unfold cubic47
 ring
theorem cubic47_dvd {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  {M a b c d:K[X]} (f: ∀ z∈S,M∣cubic47 (zc47 q z) a b c d):
  M∣a∧M∣b∧M∣c∧M∣d:=
 cubic47_closed hq hs (fun u=> M∣u) (fun u v=> dvd_sub u v)
  (fun x _ _ h=> dvd_mul_of_dvd_right h x) (fun n=> n.dvd_mul_left.mp) f
theorem cubic47_deg {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  {n:ℕ} {a b c d:K[X]} (f: ∀z∈S,(cubic47 (zc47 q z) a b c d).natDegree≤ n):
  a.natDegree≤ n∧b.natDegree≤ n∧c.natDegree≤ n∧d.natDegree≤ n:=by
 refine cubic47_closed hq hs (fun u=> u.natDegree≤ n)
  (fun {u v} hu hv=> (natDegree_sub_le u v).trans (max_le hu hv)) ?_ ?_ f
 ·intro x u hx hu
  exact (natDegree_mul_le.trans (by omega):(x*u).natDegree≤ n)
 ·intro x u hx hu
  by_cases hz:u=0
  ·simp[hz]
  rw[natDegree_mul hx.ne_zero hz] at hu
  omega
private theorem cubic47_diff {q:ℕ} (hq:q=1∨q=2) {S:Finset K}
  (i:K) (F:K→K[X]):
  ∃ G:K→K[X],∀ z∈S.erase i,F i+(zc47 q z-zc47 q i)*G z=F z:=by
 have e: ∀ z,∃ v:K[X],z∈S.erase i→F i+(zc47 q z-zc47 q i)*v=F z:=by
  intro z
  by_cases h:z∈S.erase i
  ·obtain ⟨v,hv⟩:=(show zc47 q z-zc47 q i∣F z-F i from (zc47_unit hq (Finset.mem_erase.mp h).1).dvd)
   exact ⟨v,fun _=> by rw[←hv];abel⟩
  exact ⟨0,fun h'=> (h h').elim⟩
 choose G h using e
 exact ⟨G,h⟩
theorem cubic47_solve {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card) (F:K→K[X]):
  ∃ a b c d:K[X],∃ U⊆S,4≤ U.card∧∀ z∈U,cubic47 (zc47 q z) a b c d=F z:=by
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have h2:=Finset.card_erase_of_mem hi
 obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have h1:=Finset.card_erase_of_mem hj
 obtain ⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase j).card)
 have h0:=Finset.card_erase_of_mem hk
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<(((S.erase i).erase j).erase k).card)
 obtain ⟨G,hg⟩:=cubic47_diff (S:=S) hq i F
 obtain ⟨H,hh⟩:=cubic47_diff (S:=S.erase i) hq j G
 obtain ⟨J,hu⟩:=cubic47_diff (S:=(S.erase i).erase j) hq k H
 simp only[Finset.mem_erase] at hj hk hl
 let c:=H k-zc47 q k*J l
 let a:=G j-zc47 q j*c
 let b:=c-zc47 q j*J l
 refine ⟨F i-zc47 q i*a,a-zc47 q i*b,b-zc47 q i*J l,J l,{i,j,k,l},?_,?_,?_⟩
 ·intro z hz
  simp only[Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with h|h|h|h<;>subst z
  exact hi
  exact hj.2
  exact hk.2.2
  exact hl.2.2.2
 ·have ij:=Ne.symm hj.1
  have ik:=Ne.symm hk.2.1
  have il:=Ne.symm hl.2.2.1
  have jk:=Ne.symm hk.1
  have jl:=Ne.symm hl.2.1
  have kl:=Ne.symm hl.1
  simp[ij,ik,il,jk,jl,kl]
 intro z hz
 have pack:cubic47 (zc47 q z) (F i-zc47 q i*a) (a-zc47 q i*b) (b-zc47 q i*J l) (J l) =
   F i+(zc47 q z-zc47 q i)*(G j+(zc47 q z-zc47 q j)*(H k+(zc47 q z-zc47 q k)*J l)):=by
  unfold cubic47 a b c
  ring
 rw[pack]
 simp only[Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz with h|h|h|h<;>subst z
 ·simp
 ·simp only[sub_self,zero_mul,add_zero]
  exact hg _ (Finset.mem_erase.mpr hj)
 ·rw[sub_self,zero_mul,add_zero,hh _ (by simpa only [Finset.mem_erase] using hk)]
  exact hg _ (Finset.mem_erase.mpr hk.2)
 ·rw[hu _ (by simpa only [Finset.mem_erase] using hl),
   hh _ (by simpa only [Finset.mem_erase] using hl.2)]
  exact hg _ (Finset.mem_erase.mpr hl.2.2)
end
section
open B6401ContactKerD B6401QuotInterp
private theorem dcontact (D:KerD45Data):
  D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
 have hFdeg:D.F.natDegree≤1:=by
  unfold F
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
  dsimp only[Function.comp_apply]
  have hm:=(mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine natDegree_mul_le.trans ?_
  have h1:(cC (D.f_coord e)).natDegree=0:=by unfold cC;simp
  have h2:(kerDBasisPoly (A:=Fld) e.1).natDegree≤ e.1.1+e.1.2.1:=by
   unfold kerDBasisPoly cR cY cX
   refine natDegree_mul_le.trans ?_
   have hb:((C X^2:ContactPoly Fld)^e.1.2.2.1).natDegree=0:=by
    rw[← map_pow,← map_pow,natDegree_C]
   rw[hb,add_zero]
   refine natDegree_mul_le.trans ?_
   have ha:((C (C X)^2:ContactPoly Fld)^e.1.2.2.2).natDegree=0:=by
    rw[← map_pow,← map_pow,natDegree_C]
   rw[ha,add_zero]
   refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
   refine natDegree_pow_le.trans ?_
   have hlin:(C X+C (C X)*X:ContactPoly Fld).natDegree≤1:=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
   simpa only [mul_one] using (Nat.mul_le_mul_left e.1.2.1 hlin)
  omega
 have hv:evalContact D.F D.P=0:=by unfold F;exact D.hFvan
 rw[B6407ScalarSecant.eval_linear D.F hFdeg] at hv
 rw[mul_comm D.P.derivative];unfold f0 f1;exact hv
theorem fp_eq (D:KerD45Data):
  D.f1.eval D.P=D.gj 2*D.P^4+D.gj 1*D.P^2+D.gj 0:=by
 rw[D.f1_eq_sum,Fin.sum_univ_three]
 norm_num[eval_add,eval_mul,eval_C,eval_X]
 ring
theorem up_fp (S:KerD45Syzygy D):(S.UP*D.f1.eval D.P).derivative=0:=by
 have one (j:Fin 3):(S.UP*D.gj j).derivative=
   delta S*((D.Pj j).comp (X^2)+D.P*(D.Bj j).comp (X^2)+D.P.derivative*D.gj j):=by
  rw[UP,add_mul,mul_comm S.R,derivative_add,syzygy_derivative,derivative_mul,
    derivative_mul,derivative_comp_square,gj_derivative]
  unfold delta;ring
 have two:=dcontact D
 rw[D.f0_eq_sum,Fin.sum_univ_three,fp_eq] at two
 norm_num[eval_add,eval_mul,eval_C,eval_X] at two
 rw[fp_eq,mul_add,mul_add,←mul_assoc,←mul_assoc S.UP,
   derivative_add,derivative_add,derivative_mul,derivative_fourth,one,
   derivative_mul,derivative_square,one,one]
 linear_combination delta S*two
noncomputable def fits47 (S:KerD45Syzygy D):=highPlaneSites S ∩ D.Az
structure Shift (S:KerD45Syzygy D) where
 L0:K[X]
 T0:K[X]
 ln:L0≠0
 tn:T0≠0
 lu:S.UP=loc (fits47 S)*L0
 tf:D.f1.eval D.P=loc (fits47 S)^3*T0
 ltflat:(L0*T0).derivative=0
 ld:(loc (fits47 S)).natDegree+L0.natDegree≤(delta S).natDegree+wY+over47 S
 td:3*(loc (fits47 S)).natDegree+T0.natDegree≤4*wY+cost D
theorem shift47 (S:KerD45Syzygy D):Nonempty (Shift S):=by
 have lu:loc (fits47 S)∣S.UP:=by
  rw[←pow_one (loc (fits47 S))]
  apply loc_dvd_pow
  intro j h
  obtain ⟨u,a⟩:=Finset.mem_inter.mp h
  rw[pow_one]
  exact S.dvd_UP_of_isU0 j a (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).2
 have tf:loc (fits47 S)^3∣D.f1.eval D.P:=by
  apply loc_dvd_pow
  intro j h
  obtain ⟨u,a⟩:=Finset.mem_inter.mp h
  have:=(Finset.mem_filter.mp u).2
  exact (pow_dvd_pow _ (by omega:3≤2*D.k j-1)).trans (D.pow_dvd_f1_eval_P j a)
 obtain ⟨L0,hL⟩:=lu
 obtain ⟨T0,hT⟩:=tf
 have an:=loc_nonzero (fits47 S)
 have ln:=right_ne_zero_of_mul (show loc (fits47 S)*L0≠0 by rw[←hL];exact S.UP_ne_zero)
 have tn:=right_ne_zero_of_mul (show loc (fits47 S)^3*T0≠0 by rw[←hT];exact D.f1_eval_P_ne_zero)
 refine ⟨⟨L0,T0,ln,tn,hL,hT,?_,?_,?_⟩⟩
 ·have eq:=up_fp S
  rw[hL,hT,show loc (fits47 S)*L0*(loc (fits47 S)^3*T0)=loc (fits47 S)^4*(L0*T0) by ring,
    derivative_mul,derivative_fourth,zero_mul,zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ an)
 ·have e:=S.natDegree_UP_le_max
  rw[hL,natDegree_mul an ln] at e
  unfold delta over47;unfold delta
  rw[natDegree_comp_X_sq];omega
 ·have e:=D.natDegree_f1_eval_P_le
  rw[hT,natDegree_mul (pow_ne_zero _ an) tn,natDegree_pow] at e
  have:=D.hWF_lo
  unfold cost;norm_num[wY] at *;omega
end
section
set_option maxHeartbeats 650000
open B6407NativeLabelAssembly
structure Family47 (S:Finset K) (q:ℕ) where
 a:K→K[X]
 b:K→K[X]
 c:K→K[X]
 H:K[X]
 Y0:K[X]
 Y1:K[X]
 hn:H≠0
 hd:2018455≤ H.natDegree
 hu:H.natDegree≤2097152
 hs:Squarefree H
 an: ∀ z∈S,a z≠0
 ad: ∀ z∈S,(a z).natDegree≤352548
 bd: ∀ z∈S,(b z).natDegree≤352548
 cd: ∀ z∈S,(c z).natDegree≤4546848
 cf: ∀z∈S,(c z).natDegree≤2449696+H.natDegree
 fit: ∀ z∈S,H^3∣c z+a z*(Y0+C (z^q)*Y1)^4+H*b z*(Y0+C (z^q)*Y1)^2
 support: ∀ z∈S,(a z).natDegree+1744604≤H.natDegree
 noRoot: ∀ z∈S,∀ N T:K[X],T≠0→a z*N^4+H*b z*T^2*N^2+c z*T^4=0→False
 roots52:K[X]
 rootRows52:∀z∈S,roots52∣a z∧roots52^2∣b z ∧
  (a z).natDegree≤(min 318851 (314500+roots52.natDegree/5))+roots52.natDegree∧(b z).natDegree≤(min 318851 (314500+roots52.natDegree/5))+roots52.natDegree
 support53:∀z∈S,(a z).natDegree+2097152≤(min 318851 (314500+roots52.natDegree/5))+roots52.natDegree+H.natDegree
 cf60:∀z∈S,(c z).natDegree≤2097148+(min 318851 (314500+roots52.natDegree/5))+roots52.natDegree+H.natDegree
 rootsHigh64:∀ z∈S,roots52∣H
 fit67:∀z∈S,H^3*roots52^2∣c z+a z*(Y0+C (z^q)*Y1)^4+H*b z*(Y0+C (z^q)*Y1)^2
namespace Family47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
def Dependent:Prop:=
 ∃ U V R T:K[X],(U≠0∨V≠0∨R≠0∨T≠0) ∧
   ∀ z∈S,f.a z*(U+C (z^q)^4*V)=f.b z*(R+C (z^q)^2*T)
def Linear:Prop:=
 ∃ U V R:K[X],R≠0∧∀ z∈S,f.a z*(U+C (z^q)^2*V)=f.b z*R
end Family47
end
section
set_option maxHeartbeats 850000
namespace Family47
section
theorem unit47 {p:K[X]} (pn:p≠0):IsUnit p↔p.natDegree=0:=by
 rw[isUnit_iff_degree_eq_zero,degree_eq_natDegree pn]
 simp
theorem reduce47 (a b:K[X]) (an:a≠0∨b≠0):
  ∃ c A B:K[X],c≠0∧a=c*A∧b=c*B∧IsCoprime A B:=by
 let c:=EuclideanDomain.gcd a b
 obtain ⟨A,hA⟩:c∣a:=EuclideanDomain.gcd_dvd_left ..
 obtain ⟨B,hB⟩:c∣b:=EuclideanDomain.gcd_dvd_right ..
 have cn:c≠0:=by
  intro z
  rw[z,zero_mul] at hA hB
  exact an.elim (fun h=> h hA) (fun h=> h hB)
 refine ⟨c,A,B,cn,hA,hB,EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
 apply mul_left_cancel₀ cn
 rw[mul_one]
 calc
  _=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by
   linear_combination -(EuclideanDomain.gcdA a b)*hA-(EuclideanDomain.gcdB a b)*hB
  _=c:=(EuclideanDomain.gcd_eq_gcd_ab a b).symm
theorem sumDiv47 {S:Finset K} (M:K[X]) (mn:M≠0) (d:K→ K[X])
  (hd: ∀z∈S,d z∣M)
  (few: ∀ p:K[X],¬IsUnit p→(S.filter fun z=> p∣d z).card≤3):
  ∑ z∈S,(d z).natDegree≤3*M.natDegree:=by
 by_cases u:IsUnit M
 ·have eq: ∑ z∈S,(d z).natDegree=0:=Finset.sum_eq_zero fun z hz=> by
   have n:=isUnit_of_dvd_unit (hd z hz) u
   exact (unit47 n.ne_zero).mp n
  omega
 obtain ⟨p,hp,c,mc⟩:=WfDvdMonoid.exists_irreducible_factor u mn
 have pn:=hp.ne_zero
 have cn:c≠0:=right_ne_zero_of_mul (mc ▸ mn:p*c≠0)
 have pd:0< p.natDegree:=Nat.pos_of_ne_zero (mt (unit47 pn).mpr hp.not_isUnit)
 have md:M.natDegree=p.natDegree+c.natDegree:=by rw[mc,natDegree_mul pn cn]
 have drop: ∀z∈S,∃ v:K[X],v∣c∧v∣d z ∧
   (d z).natDegree=v.natDegree+(if p∣d z then p.natDegree else 0):=by
  intro z hz
  have dM:=hd z hz
  have dn:=ne_zero_of_dvd_ne_zero mn dM
  rw[mc] at dM
  by_cases h:p∣d z
  ·obtain ⟨v,hv⟩:=h
   rw[hv] at dM dn
   refine ⟨v,(mul_dvd_mul_iff_left pn).mp dM,hv ▸ dvd_mul_left _ _,?_⟩
   rw[ite_eq_left (show p∣d z from ⟨v,hv⟩),hv,natDegree_mul pn (right_ne_zero_of_mul dn)]
   omega
  ·have hcop:=(hp.coprime_iff_not_dvd.mpr h).symm
   exact ⟨d z,hcop.dvd_of_dvd_mul_left dM,dvd_refl _,by rw[ite_eq_right h,Nat.add_zero]⟩
 choose! e ed ed' he using drop
 have hh: ∀ t:K[X],¬IsUnit t→(S.filter fun z=> t∣e z).card≤3:=by
  intro t ht
  apply le_trans _ (few t ht)
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz,he'⟩:=Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,he'.trans (ed' z hz)⟩
 have hsum:=sumDiv47 (S:=S) c cn e ed hh
 rw[Finset.sum_congr rfl he,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,
   smul_eq_mul]
 have lim:=Nat.mul_le_mul_right p.natDegree (few p hp.not_isUnit)
 omega
termination_by M.natDegree
decreasing_by omega
theorem manyUnit47 {S:Finset K} {M:K[X]} (mn:M≠0) (d:K→ K[X])
  (hd: ∀z∈S,d z∣M)
  (few: ∀ p:K[X],¬IsUnit p→(S.filter fun z=> p∣d z).card≤3):
  S.card≤(S.filter fun z=> IsUnit (d z)).card+3*M.natDegree:=by
 have e:(S.filter fun z=> ¬IsUnit (d z)).card≤3*M.natDegree:=by
  apply le_trans _ (sumDiv47 M mn d hd few)
  have pt (z:K) (hz:z∈S):
    (if ¬IsUnit (d z) then 1 else 0)≤(d z).natDegree:=by
   split
   ·rename_i h
    have:=mt (unit47 (ne_zero_of_dvd_ne_zero mn (hd z hz))).mpr h
    omega
   exact Nat.zero_le _
  simpa only [Finset.sum_boole,Nat.cast_id] using Finset.sum_le_sum pt
 have:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=> IsUnit (d z))
 omega
end
section
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable def ax47 (x R T:K[X]):=R+x*T
noncomputable def bx47 (x U V W:K[X]):=U+x*V+x^2*W
noncomputable def rs47 (R T U V W:K[X]):=T^2*U-R*T*V+R^2*W
theorem rs47_ideal (x R T U V W:K[X]):
  rs47 R T U V W=T^2*bx47 x U V W+ax47 x R T*((R-x*T)*W-T*V):=by
 unfold ax47 bx47 rs47
 ring
structure Pair47 (lin:Prop) (R T U V W:K[X]):Prop where
 active: ∀z∈S,ax47 (zc47 q z) R T≠0
 rel: ∀z∈S,f.a z*bx47 (zc47 q z) U V W=f.b z*ax47 (zc47 q z) R T
 low:lin→T=0∧W=0
 high: ¬lin→V=0∧rs47 R T U V W≠0
def primitivePair47 (R T U V W:K[X]):Prop:=
 ∀d:K[X],d∣R→d∣T→d∣U→d∣V→d∣W→IsUnit d
variable {f} {R T U V W:K[X]} {lin:Prop}
theorem primitive47 {R T U V W:K[X]} (s:Pair47 f lin R T U V W) (hs:4≤ S.card):
  ∃ r t u v w:K[X],Pair47 f lin r t u v w∧primitivePair47 r t u v w:=by
 by_cases ok:primitivePair47 R T U V W
 ·exact ⟨R,T,U,V,W,s,ok⟩
 unfold primitivePair47 at ok
 push Not at ok
 obtain ⟨d,⟨r,rfl⟩,⟨t,rfl⟩,⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,nd⟩:=ok
 have ha (x:K[X]):ax47 x (d*r) (d*t)=d*ax47 x r t:=by unfold ax47;ring
 have hb (x:K[X]):bx47 x (d*u) (d*v) (d*w)=d*bx47 x u v w:=by unfold bx47;ring
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have dn:d≠0:=by
  have:=s.active i hi
  rw[ha] at this
  exact left_ne_zero_of_mul this
 have sx:Pair47 f lin r t u v w:=by
  constructor
  ·intro z hz
   have:=s.active z hz
   rw[ha] at this
   exact right_ne_zero_of_mul this
  ·intro z hz
   have e:=s.rel z hz
   rw[ha,hb,mul_left_comm,mul_left_comm (f.b z)] at e
   exact mul_left_cancel₀ dn e
  ·intro h
   obtain ⟨a,b⟩:=s.low h
   exact ⟨(mul_eq_zero.mp a).resolve_left dn,(mul_eq_zero.mp b).resolve_left dn⟩
  ·intro h
   obtain ⟨a,b⟩:=s.high h
   refine ⟨(mul_eq_zero.mp a).resolve_left dn,fun z=> b ?_⟩
   calc
    _=d^3*rs47 r t u v w:=by unfold rs47;ring
    _=0:=by rw[z,mul_zero]
 have dp:0< d.natDegree:=Nat.pos_of_ne_zero (mt (unit47 dn).mpr nd)
 have lt:max r.natDegree t.natDegree < max (d*r).natDegree (d*t).natDegree:=by
  by_cases rn:r=0
  ·have nn:t≠0:=by
    intro z
    have:=sx.active i hi
    simp[ax47,rn,z] at this
   rw[rn,natDegree_zero,natDegree_mul dn nn]
   omega
  by_cases tn:t=0
  ·rw[tn,natDegree_zero,natDegree_mul dn rn]
   omega
  rw[natDegree_mul dn rn,natDegree_mul dn tn]
  omega
 exact primitive47 sx hs
termination_by max R.natDegree T.natDegree
decreasing_by subst_vars;exact lt
theorem Pair47.control (s:Pair47 f lin R T U V W) (hq:q=1∨q=2) (hs:4≤ S.card):
  ∃ M:K[X],M≠0∧M.natDegree≤352548+3*max R.natDegree T.natDegree ∧
   ∀z∈S,∀d:K[X],d∣ax47 (zc47 q z) R T→d∣bx47 (zc47 q z) U V W→d∣M:=by
 by_cases l:lin
 ·obtain ⟨ht,_⟩:=s.low l
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
  have h:=s.active i hi
  rw[ax47,ht,mul_zero,add_zero] at h
  refine ⟨R,h,by omega,?_⟩
  intro z hz d a b
  simpa only [ax47,ht,mul_zero,add_zero] using a
 obtain ⟨v,n⟩:=s.high l
 let k:=352548+max R.natDegree T.natDegree
 have cap (z:K) (hz:z∈S):
   (cubic47 (zc47 q z) U V W 0).natDegree≤ k:=by
  have hz0:(ax47 (zc47 q z) R T).natDegree≤ max R.natDegree T.natDegree:=by
   unfold ax47
   apply (natDegree_add_le _ _).trans
   exact max_le_max le_rfl (by rw[zc47_const];exact natDegree_C_mul_le _ _)
  have hp:(f.a z*bx47 (zc47 q z) U V W).natDegree≤ k:=by
   rw[s.rel z hz]
   exact natDegree_mul_le.trans (Nat.add_le_add (f.bd z hz) hz0)
  rw[cubic47,mul_zero,add_zero]
  change (bx47 (zc47 q z) U V W).natDegree≤ k
  by_cases nn:bx47 (zc47 q z) U V W=0
  ·simp[nn]
  rw[natDegree_mul (f.an z hz) nn] at hp
  omega
 obtain ⟨bu,_,bw,_⟩:=cubic47_deg hq hs cap
 refine ⟨rs47 R T U V W,n,?_,?_⟩
 ·rw[rs47,v,mul_zero,sub_zero]
  have a1:=natDegree_mul_le (p:=T^2) (q:=U)
  have a2:=natDegree_mul_le (p:=R^2) (q:=W)
  rw[natDegree_pow] at a1 a2
  dsimp[k] at bu bw
  exact (natDegree_add_le _ _).trans (by omega)
 ·intro z hz d a b
  rw[rs47_ideal (zc47 q z)]
  exact dvd_add (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_left a _)
end
section
theorem scale47 (a b E D:K[X]) (an:a≠0) (en:E≠0) (eq:a*D=b*E):
  ∃ n d:K[X],n≠0∧d≠0∧n*E=d*a∧n*D=d*b∧IsCoprime d n∧d∣E∧d∣D:=by
 obtain ⟨m,n,d,mn,h1,h2,cop⟩:=reduce47 a E (Or.inl an)
 have dn:d≠0:=right_ne_zero_of_mul (h2 ▸ en:m*d≠0)
 have nn:n≠0:=right_ne_zero_of_mul (h1 ▸ an:m*n≠0)
 have e:n*D=d*b:=by
  apply mul_left_cancel₀ mn
  rw[←mul_assoc,←mul_assoc,←h1,←h2,eq,mul_comm]
 exact ⟨n,d,nn,dn,by rw[h1,h2];ring,e,cop.symm,by rw[h2];exact dvd_mul_left _ _,
  cop.symm.dvd_of_dvd_mul_left ⟨b,e⟩⟩
theorem factor47 {a b E D n d:K[X]} (one:IsUnit d) (e:n*E=d*a) (r:n*D=d*b):
  ∃ v:K[X],a=v*E∧b=v*D:=by
 obtain ⟨v,hv⟩:=(show d∣n from one.dvd)
 rw[hv,mul_assoc] at e r
 exact ⟨v,((one.mul_right_inj).mp e).symm,((one.mul_right_inj).mp r).symm⟩
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
variable {R T U V W:K[X]} {lin:Prop}
theorem Pair47.many (s:Pair47 f lin R T U V W) (hq:q=1∨q=2) (hs:100000000≤ S.card)
  (prim:primitivePair47 R T U V W):
  ∃ Xs⊆S,S.card≤ Xs.card+4230576 ∧
   ∀z∈Xs,∃ v:K[X],f.a z=v*ax47 (zc47 q z) R T∧f.b z=v*bx47 (zc47 q z) U V W:=by
 obtain ⟨M,mn,md,mf⟩:=s.control hq (by omega)
 have vals (z:K) (hz:z∈S):=scale47 _ _ _ _ (f.an z hz) (s.active z hz) (s.rel z hz)
 choose! n d nn dn left right cop da db using vals
 have div (z:K) (hz:z∈S):=mf z hz (d z) (da z hz) (db z hz)
 have few (p:K[X]) (np: ¬IsUnit p):(S.filter fun z=> p∣d z).card≤3:=by
  by_contra! h
  let B:=S.filter fun z=> p∣d z
  have e (z:K) (hz:z∈B):p∣cubic47 (zc47 q z) R T 0 0:=by
   obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
   simpa only [cubic47,ax47,mul_zero,add_zero] using j.trans (da z i)
  have v (z:K) (hz:z∈B):p∣cubic47 (zc47 q z) U V W 0:=by
   obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
   simpa only [cubic47,bx47,mul_zero,add_zero] using j.trans (db z i)
  have hb:4≤ B.card:=h
  obtain ⟨i,j,_⟩:=cubic47_dvd hq hb e
  obtain ⟨k,l,m,_⟩:=cubic47_dvd hq hb v
  exact np (prim p i j k l m)
 have sm:=sumDiv47 M mn d div few
 let k:=3*M.natDegree/99999997
 let A:=S.filter fun z=> (d z).natDegree≤ k
 have hA:4≤ A.card:=by
  by_contra! no
  let B:=S.filter fun z=> ¬(d z).natDegree≤ k
  have size:A.card+B.card=S.card:=Finset.card_filter_add_card_filter_not ..
  have low:99999997*(k+1)≤3*M.natDegree:=calc
   _≤ B.card*(k+1):=Nat.mul_le_mul_right _ (by omega)
   _ = ∑ _z∈B,(k+1):=by rw[Finset.sum_const,smul_eq_mul]
   _ ≤ ∑ z∈B,(d z).natDegree:=by
     apply Finset.sum_le_sum
     intro z hz
     exact Nat.lt_of_not_ge (Finset.mem_filter.mp hz).2
   _ ≤ ∑ z∈S,(d z).natDegree:=Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
   _≤3*M.natDegree:=sm
  unfold k at low
  omega
 have bound (z:K) (hz:z∈A):
   (cubic47 (zc47 q z) R T 0 0).natDegree≤ k+352548:=by
  obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
  have le:(n z*ax47 (zc47 q z) R T).natDegree≤ k+352548:=by
   rw[left z i]
   exact natDegree_mul_le.trans (Nat.add_le_add j (f.ad z i))
  rw[natDegree_mul (nn z i) (s.active z i)] at le
  simp only[cubic47,mul_zero,add_zero]
  unfold ax47 at le
  omega
 obtain ⟨r,t,_⟩:=cubic47_deg hq hA bound
 have cost:3*M.natDegree≤4230576:=by unfold k at r t;omega
 refine ⟨_,Finset.filter_subset (fun z=> IsUnit (d z)) S,
  (manyUnit47 mn d div few).trans (Nat.add_le_add_left cost _),?_⟩
 intro z hz
 obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
 exact factor47 j (left z i) (right z i)
end
section
theorem cubic47_transfer {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  {M a b c d:K[X]} (f: ∀z∈S,M∣cubic47 (zc47 q z) a b c d) (x:K[X]):
  M∣cubic47 x a b c d:=by
 obtain ⟨i,j,k,l⟩:=cubic47_dvd hq hs f
 exact dvd_add (dvd_add (dvd_add i (dvd_mul_of_dvd_right j _)) (dvd_mul_of_dvd_right k _))
  (dvd_mul_of_dvd_right l _)
theorem degCubic47 (q:ℕ) (z:K) {a b c d:K[X]} {n:ℕ}
  (ad:a.natDegree≤ n) (bd:b.natDegree≤ n) (cd:c.natDegree≤ n) (dd:d.natDegree≤ n):
  (cubic47 (zc47 q z) a b c d).natDegree≤ n:=by
 have cz:=zc47_deg q z
 have z1:=natDegree_mul_le (p:=zc47 q z) (q:=b)
 have z2:=natDegree_mul_le (p:=zc47 q z^2) (q:=c)
 have z3:=natDegree_mul_le (p:=zc47 q z^3) (q:=d)
 rw[natDegree_pow] at z2 z3
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ad (by omega)))
   (by omega))) (by omega))
theorem vanish47 {H zz:K[X]} (hd:2018455≤ H.natDegree)
  (zd:zz.natDegree≤5957040) (h:H^3∣zz):zz=0:=by
 by_contra n
 have:=natDegree_le_of_dvd h n
 rw[natDegree_pow] at this
 omega
theorem linCubic47 (x a b c d g p r u v:K[X]):
  cubic47 x a b c d+g*cubic47 x p r u v =
  cubic47 x (a+g*p) (b+g*r) (c+g*u) (d+g*v):=by
 unfold cubic47
 ring
theorem cubic47_scale (x a b c d g:K[X]):
  cubic47 x (g*a) (g*b) (g*c) (g*d)=g*cubic47 x a b c d:=by
 unfold cubic47
 ring
theorem cog47 {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  {H g a b c d p r u v:K[X]}
  (e: ∀z∈S,H^3∣cubic47 (zc47 q z) a b c d+g*cubic47 (zc47 q z) p r u v)
  (x:K[X]):H^3∣cubic47 x a b c d+g*cubic47 x p r u v:=by
 simp only[linCubic47] at e ⊢
 exact cubic47_transfer hq hs e x
def Token47 (H p r u v g a b c d:K[X]):Prop:=
 g≠0∧g.natDegree≤1410192 ∧
 a.natDegree≤5604492∧b.natDegree≤5604492∧c.natDegree≤5604492∧d.natDegree≤5604492 ∧
 ∀ x:K[X],H^3∣cubic47 x a b c d+g*cubic47 x p r u v
variable {S:Finset K} {q:ℕ} {f:Family47 S q} {J:Finset K} {h:K→ K[X]} {p r u v:K[X]}
theorem mkToken47 (hq:q=1∨q=2) (s:J⊆S) (hs:4≤ J.card)
  (hn: ∀ z∈J,h z≠0) (hd: ∀ z∈J,(h z).natDegree≤352548)
  (fit: ∀ z∈J,f.H^3∣f.c z+h z*cubic47 (zc47 q z) p r u v):
  ∃ g a b c d:K[X],Token47 f.H p r u v g a b c d:=by
 obtain ⟨L,lj,lc⟩:=Finset.exists_subset_card_eq hs
 let g:= ∏ z∈L,h z
 let j:=fun z:K=> ∏ y∈L.erase z,h y
 have pd (U:Finset K) (sub:U⊆J):(∏ i∈U,h i).natDegree≤ U.card*352548:=by
  apply (natDegree_prod_le U h).trans
  have d:=Finset.sum_le_sum (s:=U) (f:=fun i=> (h i).natDegree) (g:=fun _=> 352548)
   (fun z hz=> hd z (sub hz))
  rw[Finset.sum_const,smul_eq_mul] at d
  exact d
 obtain ⟨a,b,c,d,T,tl,tc,sol⟩:=cubic47_solve hq (le_of_eq lc.symm) (fun z=> j z*f.c z)
 have bound (z:K) (hz:z∈T):(cubic47 (zc47 q z) a b c d).natDegree≤5604492:=by
  rw[sol z hz]
  have jd:=pd (L.erase z) ((Finset.erase_subset z L).trans lj)
  rw[Finset.card_erase_of_mem (tl hz),lc] at jd
  exact natDegree_mul_le.trans (Nat.add_le_add jd (f.cd z (s (lj (tl hz)))))
 obtain ⟨ad,bd,cd,dd⟩:=cubic47_deg hq tc bound
 refine ⟨g,a,b,c,d,Finset.prod_ne_zero_iff.mpr (fun z hz=> hn z (lj hz)),
  ?_,ad,bd,cd,dd,?_⟩
 ·have:=pd L lj
  rw[lc] at this
  exact this
 apply cog47 hq tc
 intro z hz
 have gg:g=j z*h z:=(Finset.prod_erase_mul L h (tl hz)).symm
 rw[sol z hz,gg,mul_assoc,←mul_add]
 exact dvd_mul_of_dvd_right (fit z (lj (tl hz))) _
theorem mulCap47 {g a:K[X]} {n:ℕ} (gn:g≠0) (h:(g*a).natDegree≤ n):
  a.natDegree≤ n:=by
 by_cases an:a=0
 ·simp[an]
 rw[natDegree_mul gn an] at h
 omega
theorem Token47.identity {g a b c d:K[X]} (t:Token47 f.H p r u v g a b c d)
  {z:K} (hz:z∈S) {h:K[X]} (hd:h.natDegree≤352548)
  (fit:f.H^3∣f.c z+h*cubic47 (zc47 q z) p r u v):
  g*f.c z=h*cubic47 (zc47 q z) a b c d:=by
 obtain ⟨_,gd,ad,bd,cd,dd,et⟩:=t
 apply sub_eq_zero.mp
 apply vanish47 f.hd
 ·exact (natDegree_sub_le _ _).trans (max_le
   (natDegree_mul_le.trans (Nat.add_le_add gd (f.cd z hz)))
   (natDegree_mul_le.trans (Nat.add_le_add hd (degCubic47 q z ad bd cd dd))))
 convert dvd_sub (dvd_mul_of_dvd_right fit g) (dvd_mul_of_dvd_right (et (zc47 q z)) h) using 1
 ring
end
section
variable {S:Finset K} {q:ℕ} {f:Family47 S q} {J:Finset K} {h:K→ K[X]} {p r u v:K[X]}
theorem exactCubic47 (hq:q=1∨q=2) (s:J⊆S) (hs:4≤ J.card)
  (hn: ∀ z∈J,h z≠0) (hd: ∀ z∈J,(h z).natDegree≤352548)
  (fit: ∀ z∈J,f.H^3∣f.c z+h z*cubic47 (zc47 q z) p r u v):
  ∃ g a b c d:K[X],Token47 f.H p r u v g a b c d ∧
   ∃ L⊆J,J.card≤ L.card+4230576∧∀ z∈L,∃ w:K[X],
    h z=w*g∧f.c z=w*cubic47 (zc47 q z) a b c d:=by
 obtain ⟨g₀,a₀,b₀,c₀,d₀,t₀⟩:=mkToken47 hq s hs hn hd fit
 let P:=fun k:ℕ=> ∃g a b c d:K[X],Token47 f.H p r u v g a b c d∧g.natDegree=k
 have ex: ∃k,P k:=⟨_,_,_,_,_,_,t₀,rfl⟩
 obtain ⟨g,a,b,c,d,tk,gd⟩:=Nat.find_spec ex
 have gn:=tk.1
 have rc (z:K) (hz:z∈J):=reduce47 (h z) g (Or.inr gn)
 choose! l n m ln lh lg co using rc
 have div (z:K) (hz:z∈J):m z∣g:=by rw[lg z hz];exact dvd_mul_left _ _
 have iden (z:K) (hz:z∈J):
   m z*f.c z=n z*cubic47 (zc47 q z) a b c d:=by
  have e:=Token47.identity tk (s hz) (hd z hz) (fit z hz)
  rw[lg z hz,lh z hz,mul_assoc,mul_assoc] at e
  exact mul_left_cancel₀ (ln z hz) e
 have few (e:K[X]) (no: ¬IsUnit e):(J.filter fun z=> e∣m z).card≤3:=by
  by_contra! hsz
  let B:=J.filter fun z=> e∣m z
  have cb:4≤ B.card:=hsz
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< B.card)
  obtain ⟨i,j⟩:=Finset.mem_filter.mp hy
  obtain ⟨G,eq⟩:=j.trans (div y i)
  have en:e≠0:=left_ne_zero_of_mul (eq ▸ gn:e*G≠0)
  have nn:G≠0:=right_ne_zero_of_mul (eq ▸ gn:e*G≠0)
  have hc (z:K) (hz:z∈B):e∣cubic47 (zc47 q z) a b c d:=by
   obtain ⟨hz,zv⟩:=Finset.mem_filter.mp hz
   exact zv.trans ((co z hz).symm.dvd_of_dvd_mul_left ⟨f.c z,(iden z hz).symm⟩)
  obtain ⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc'⟩,⟨d',hd'⟩⟩:=cubic47_dvd hq cb hc
  have mini:P G.natDegree:=by
   obtain ⟨_,gm,am,bm,cm,dm,tk'⟩:=tk
   rw[eq] at gm;rw[ha] at am;rw[hb] at bm;rw[hc'] at cm;rw[hd'] at dm
   refine ⟨G,a',b',c',d',⟨nn,mulCap47 en gm,mulCap47 en am,mulCap47 en bm,
    mulCap47 en cm,mulCap47 en dm,?_⟩,rfl⟩
   apply cog47 hq cb
   intro z hz
   obtain ⟨hz,zv⟩:=Finset.mem_filter.mp hz
   obtain ⟨m',hh⟩:=zv
   have rel:=iden z hz
   rw[ha,hb,hc',hd',cubic47_scale,hh,mul_assoc,mul_left_comm (n z)] at rel
   have rel':=mul_left_cancel₀ en rel
   have g':G=l z*m':=by
    apply mul_left_cancel₀ en
    rw[←eq,lg z hz,hh,mul_left_comm]
   have h':(n z)*(cubic47 (zc47 q z) a' b' c' d'+G*cubic47 (zc47 q z) p r u v) =
     m'*(f.c z+h z*cubic47 (zc47 q z) p r u v):=by
    rw[mul_add,←rel',g',lh z hz]
    ring
   have f1:=dvd_mul_of_dvd_right (fit z hz) m'
   rw[←h'] at f1
   have f2:=tk' (zc47 q z)
   rw[eq,ha,hb,hc',hd',cubic47_scale,mul_assoc,←mul_add] at f2
   obtain ⟨i',j',cj⟩:=co z hz
   rw[hh] at cj
   have cp:IsCoprime (n z) e:=⟨i',j'*m',by rw[←cj];ring⟩
   obtain ⟨α,β,o⟩:=cp
   convert dvd_add (dvd_mul_of_dvd_right f1 α) (dvd_mul_of_dvd_right f2 β) using 1
   linear_combination -(cubic47 (zc47 q z) a' b' c' d'+G*cubic47 (zc47 q z) p r u v)*o
  have hl:=Nat.find_min' ex mini
  have ed:0< e.natDegree:=Nat.pos_of_ne_zero (mt (unit47 en).mpr no)
  rw[eq,natDegree_mul en nn] at gd
  omega
 have nb:=manyUnit47 gn m div few
 have cap:=tk.2.1
 refine ⟨g,a,b,c,d,tk,_,Finset.filter_subset (fun z=> IsUnit (m z)) J,by omega,?_⟩
 intro z hz
 obtain ⟨hz,hu⟩:=Finset.mem_filter.mp hz
 exact factor47 hu (by rw[lh z hz,lg z hz];ring:n z*g=m z*h z) (iden z hz).symm
end
section
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
structure Pack47 (lin:Prop) where
 R:K[X]
 T:K[X]
 U:K[X]
 V:K[X]
 W:K[X]
 c₀:K[X]
 c₁:K[X]
 c₂:K[X]
 c₃:K[X]
 I₀:Finset K
 sub:I₀⊆S
 card:S.card≤ I₀.card+8461152
 low:lin→T=0∧W=0
 high: ¬lin→V=0∧rs47 R T U V W≠0
 active: ∀z∈I₀,ax47 (zc47 q z) R T≠0
 factor: ∀z∈I₀,∃h:K[X],f.a z=h*ax47 (zc47 q z) R T∧f.b z=h*bx47 (zc47 q z) U V W ∧
  f.c z=h*cubic47 (zc47 q z) c₀ c₁ c₂ c₃
 contact: ∀ z:K,f.H^3∣cubic47 (zc47 q z) c₀ c₁ c₂ c₃+
  ax47 (zc47 q z) R T*(f.Y0+C (z^q)*f.Y1)^4+
  f.H*bx47 (zc47 q z) U V W*(f.Y0+C (z^q)*f.Y1)^2
 rd:R.natDegree≤352548
 td:T.natDegree≤352548
 ud:U.natDegree≤352548
 vd:V.natDegree≤352548
 wd:W.natDegree≤352548
 c0d:c₀.natDegree≤4546848
 c1d:c₁.natDegree≤4546848
 c2d:c₂.natDegree≤4546848
 c3d:c₃.natDegree≤4546848
 c0f:c₀.natDegree≤2449696+f.H.natDegree
 c1f:c₁.natDegree≤2449696+f.H.natDegree
 c2f:c₂.natDegree≤2449696+f.H.natDegree
 c3f:c₃.natDegree≤2449696+f.H.natDegree
theorem formCubic47 (x Y₀ Y₁ H R T U V W:K[X]):
  ax47 (x^2) R T*(Y₀+x*Y₁)^4+H*bx47 (x^2) U V W*(Y₀+x*Y₁)^2 =
  cubic47 (x^2) (R*Y₀^4+H*U*Y₀^2) (T*Y₀^4+H*(U*Y₁^2+V*Y₀^2))
   (R*Y₁^4+H*(V*Y₁^2+W*Y₀^2)) (T*Y₁^4+H*W*Y₁^2):=by
 rw[show (Y₀+x*Y₁)^4=((Y₀+x*Y₁)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
 unfold ax47 bx47 cubic47
 ring
variable {f} {R T U V W:K[X]} {lin:Prop}
theorem Pair47.pack (s:Pair47 f lin R T U V W) (hq:q=1∨q=2) (hs:100000000≤ S.card):
  Nonempty (Pack47 f lin):=by
 obtain ⟨r,t,u,v,w,l,pr⟩:=primitive47 s (by omega)
 obtain ⟨J,sub,sz,hh⟩:=l.many hq hs pr
 choose! h ha hb using hh
 have hn (z:K) (hz:z∈J):h z≠0:=by
  have e:=f.an z (sub hz)
  rw[ha z hz] at e
  exact left_ne_zero_of_mul e
 have hd (z:K) (hz:z∈J):(h z).natDegree≤352548:=by
  have e:=f.ad z (sub hz)
  rw[ha z hz,mul_comm (h z)] at e
  exact mulCap47 (l.active z (sub hz)) e
 have fit (z:K) (hz:z∈J):
   f.H^3∣f.c z+h z*cubic47 (zc47 q z)
    (r*f.Y0^4+f.H*u*f.Y0^2) (t*f.Y0^4+f.H*(u*f.Y1^2+v*f.Y0^2))
    (r*f.Y1^4+f.H*(v*f.Y1^2+w*f.Y0^2)) (t*f.Y1^4+f.H*w*f.Y1^2):=by
  unfold zc47
  rw[←formCubic47]
  have e:=f.fit z (sub hz)
  rw[ha z hz,hb z hz] at e
  unfold zc47 at e
  convert e using 1
  ring
 obtain ⟨g,a,b,c,d,tk,L,lj,ln,cp⟩:=exactCubic47 hq sub (by omega) hn hd fit
 have gn:=tk.1
 have hs':4≤ L.card:=by omega
 have factor: ∀z∈L,∃j:K[X],f.a z=j*ax47 (zc47 q z) (g*r) (g*t) ∧
   f.b z=j*bx47 (zc47 q z) (g*u) (g*v) (g*w)∧f.c z=j*cubic47 (zc47 q z) a b c d:=by
  intro z hz
  obtain ⟨i,hi,ci⟩:=cp z hz
  refine ⟨i,?_,?_,ci⟩
  ·rw[ha z (lj hz),hi];unfold ax47;ring
  ·rw[hb z (lj hz),hi];unfold bx47;ring
 have dn (z:K) (hz:z∈L):
   (cubic47 (zc47 q z) (g*r) (g*t) 0 0).natDegree≤352548 ∧
   (cubic47 (zc47 q z) (g*u) (g*v) (g*w) 0).natDegree≤352548 ∧
   (cubic47 (zc47 q z) a b c d).natDegree≤4546848 ∧
   (cubic47 (zc47 q z) a b c d).natDegree≤2449696+f.H.natDegree:=by
  obtain ⟨i,x,y,z'⟩:=factor z hz
  have m:=sub (lj hz)
  have ihn:=f.an z m
  have ia:=f.ad z m
  have ib:=f.bd z m
  have ic:=f.cd z m
  have icf:=f.cf z m
  rw[x] at ihn ia
  rw[y] at ib
  rw[z'] at ic icf
  have nn:=left_ne_zero_of_mul ihn
  refine ⟨?_,?_,mulCap47 nn ic,mulCap47 nn icf⟩
  ·simpa only [cubic47,ax47,mul_zero,add_zero] using mulCap47 nn ia
  ·simpa only [cubic47,bx47,mul_zero,add_zero] using mulCap47 nn ib
 obtain ⟨ra,ta,_⟩:=cubic47_deg hq hs' (fun z hz=> (dn z hz).1)
 obtain ⟨ua,va,wa,_⟩:=cubic47_deg hq hs' (fun z hz=> (dn z hz).2.1)
 obtain ⟨ad,bd,cd,dd⟩:=cubic47_deg hq hs' (fun z hz=> (dn z hz).2.2.1)
 obtain ⟨af,bf,cf,df⟩:=cubic47_deg hq hs' (fun z hz=> (dn z hz).2.2.2)
 refine ⟨g*r,g*t,g*u,g*v,g*w,a,b,c,d,L,lj.trans sub,by omega,?_,?_,?_,factor,?_,
  ra,ta,ua,va,wa,ad,bd,cd,dd,af,bf,cf,df⟩
 ·intro j;obtain ⟨e₁,e₂⟩:=l.low j
  rw[e₁,e₂,mul_zero];exact ⟨rfl,rfl⟩
 ·intro j;obtain ⟨e₁,e₂⟩:=l.high j
  refine ⟨by rw[e₁,mul_zero],?_⟩
  have eq:rs47 (g*r) (g*t) (g*u) (g*v) (g*w)=g^3*rs47 r t u v w:=by unfold rs47;ring
  rw[eq];exact mul_ne_zero (pow_ne_zero _ gn) e₂
 ·intro z hz
  obtain ⟨j,e,_⟩:=factor z hz
  have n:=f.an z (sub (lj hz))
  rw[e] at n
  exact right_ne_zero_of_mul n
 ·intro z
  have m:=tk.2.2.2.2.2.2 (C (z^q)^2)
  rw[←formCubic47] at m
  unfold zc47
  convert m using 1
  unfold ax47 bx47
  ring
end
end Family47
end
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
section
noncomputable def row (z:K):Fin 4→K[X]:=
 ![f.a z,C (z^q)^4*f.a z,f.b z,C (z^q)^2*f.b z]
private theorem update_eq (A:Matrix (Fin 4) (Fin 4) K[X]) (i:Fin 4) (r:Fin 4→K[X]):
  (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem update_row (no: ¬f.Dependent) (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (i:Fin 4): ∃ z∈S,(A.updateRow i (f.row z)).det≠0:=by
 let L:=A.transpose.adjugate i
 have hn:L 0≠0∨L 1≠0∨L 2≠0∨L 3≠0:=by
  by_contra! h
  apply an
  have e:=update_eq A i (A i)
  rw[Matrix.updateRow_eq_self] at e
  rw[e]
  change L ⬝ᵥ A i=0
  simp[dotProduct,Fin.sum_univ_four,h]
 by_contra! h
 apply no
 refine ⟨L 0,L 1,L 2,L 3,hn,?_⟩
 intro z hz
 have e:=h z hz
 rw[update_eq] at e
 change L ⬝ᵥ f.row z=0 at e
 simp[dotProduct,Fin.sum_univ_four,row,-map_pow] at e
 linear_combination e-f.b z*(L 2+C (z^q)^2*L 3)*CharTwo.two_eq_zero (R:=K[X])
theorem select_rows (no: ¬f.Dependent):
  ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0∧∀ i,∃ z∈S,A i=f.row z:=by
 have get (m:ℕ) (hm:m≤4):
   ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0 ∧
    ∀ i:Fin 4,i.val< m → ∃ z∈S,A i=f.row z:=by
  induction m with
  | zero=> exact ⟨1,by rw[Matrix.det_one];exact one_ne_zero,fun i hi=> by omega⟩
  | succ m ih=>
   obtain ⟨A,an,old⟩:=ih (by omega)
   let j:Fin 4:=⟨m,hm⟩
   obtain ⟨z,hz,n⟩:=f.update_row no A an j
   refine ⟨_,n,?_⟩
   intro i hi
   by_cases h:i=j
   ·subst i
    exact ⟨z,hz,Matrix.updateRow_self⟩
   ·have lt:i.val< m:=by
     have:i.val≠m:=fun e=> h (Fin.ext e)
     omega
    obtain ⟨y,hy,e⟩:=old i lt
    exact ⟨y,hy,(Matrix.updateRow_ne h).trans e⟩
 obtain ⟨A,n,e⟩:=get 4 le_rfl
 exact ⟨A,n,fun i=> e i i.isLt⟩
end
section
theorem det_degree (A:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4→ℕ)
  (bounds: ∀ i j,(A i j).natDegree≤ k j):
  A.det.natDegree≤∑ j,k j:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _=> bounds (σ i) i)
theorem cramer_degree (h:ℕ) (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4→K[X])
  (bounds: ∀ i j,(A i j).natDegree≤352548)
  (rhs: ∀ i,(B i).natDegree≤2449696+h):
  A.det.natDegree≤1410192∧∀ j,(A.cramer B j).natDegree≤3507340+h:=by
 constructor
 ·exact (det_degree A (fun _=> 352548) bounds).trans (by decide)
 intro j
 rw[Matrix.cramer_apply]
 apply (det_degree _ (fun i=> if i=j then 2449696+h else 352548) ?_).trans
 ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
 intro i l
 by_cases e:l=j
 ·subst l
  rw[ite_eq_left rfl,Matrix.updateCol_self]
  exact rhs i
 rw[ite_eq_right e,Matrix.updateCol_ne e]
 exact bounds i l
theorem row_degree (z:K) (hz:z∈S) (i:Fin 4):
  (f.row z i).natDegree≤352548:=by
 have aux (n:ℕ) {p:K[X]} (d:p.natDegree≤352548):
   (C (z^q)^n*p).natDegree≤352548:=by
  apply natDegree_mul_le.trans
  rw[←map_pow,natDegree_C,zero_add]
  exact d
 fin_cases i
 ·exact f.ad z hz
 ·exact aux 4 (f.ad z hz)
 ·exact f.bd z hz
 ·exact aux 2 (f.bd z hz)
noncomputable def target:Fin 4→K[X]:= ![f.Y0^4,f.Y1^4,f.H*f.Y0^2,f.H*f.Y1^2]
theorem row_fit (z:K) (hz:z∈S):
  f.H^3∣f.c z+f.row z ⬝ᵥ f.target:=by
 have e:=f.fit z hz
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2] at e
 convert e using 1
 simp[row,target,dotProduct,Fin.sum_univ_four]
 ring
theorem rowJet67 (z:K) (hz:z∈S):
  f.H^3*f.roots52^2∣f.c z+f.row z ⬝ᵥ f.target:=by
 have e:=f.fit67 z hz
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2] at e
 convert e using 1
 simp[row,target,dotProduct,Fin.sum_univ_four]
 ring
theorem cramer_fit (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4→K[X])
  (h: ∀ i,f.H^3∣B i+A i ⬝ᵥ f.target):
  ∀ j,f.H^3∣A.cramer B j+A.det*f.target j:=by
 have h':A.cramer B+A.det • f.target=A.adjugate *ᵥ (B+A *ᵥ f.target):=by
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,
    Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 intro j
 change f.H^3∣(A.cramer B+A.det • f.target) j
 rw[h']
 change f.H^3∣∑ i,A.adjugate j i*(B i+A i ⬝ᵥ f.target)
 apply Finset.dvd_sum
 intro i _
 exact dvd_mul_of_dvd_right (h i) _
end
section
noncomputable def recv:Fin 2→K[X]:= ![f.Y0,f.Y1]
structure Span47 where
 D:K[X]
 dn:D≠0
 dd:D.natDegree≤1410192
 U:Fin 2→K[X]
 V:Fin 2→K[X]
 u:Fin 2→K[X]
 v:Fin 2→K[X]
 ud: ∀ i,(U i).natDegree≤3507340
 vd: ∀ i,(V i).natDegree≤5604492
 sharpU: ∀ i,(U i).natDegree+4194304≤3507340+2*f.H.natDegree
 sharpV: ∀ i,(V i).natDegree≤3507340+f.H.natDegree
 ui: ∀ i,U i=D*(f.recv i)^2+f.H^2*u i
 vi: ∀ i,V i=D*(f.recv i)^4+f.H^3*v i
private theorem v_aux (p D y:K[X]) (h:f.H^3∣p+D*y^4):
  ∃ v,p=D*y^4+f.H^3*v:=by
 obtain ⟨v,e⟩:=h
 exact ⟨v,by rw[←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]⟩
private theorem u_aux (p D y:K[X]) (h:f.H^3∣p+D*(f.H*y^2))
  (d:p.natDegree+4194304≤3507340+3*f.H.natDegree):
  ∃ U u,U=D*y^2+f.H^2*u∧U.natDegree+4194304≤3507340+2*f.H.natDegree ∧
   f.H*U=p∧p+D*(f.H*y^2)=f.H^3*u:=by
 obtain ⟨u,e⟩:=h
 let U:=D*y^2+f.H^2*u
 have E:f.H*U=p:=by
  unfold U
  linear_combination -e+D*f.H*y^2*CharTwo.two_eq_zero (R:=K[X])
 refine ⟨U,u,rfl,?_,E,e⟩
 have b:=f.hd
 by_cases n:U=0
 ·rw[n,natDegree_zero];omega
 rw[←E,natDegree_mul f.hn n] at d
 omega
private theorem cramerFence53 (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4→K) (hz:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (B:Fin 4→K[X]) (fit:∀i,f.H^3*f.roots52^2∣B i+A i ⬝ᵥ f.target)
  (j:Fin 4) (hi:j=2∨j=3) (u:K[X]) (eq:A.cramer B j+A.det*f.target j=f.H^3*u):
  f.roots52^6∣u:=by
 let C0:=B+A *ᵥ f.target
 have cp:A.cramer C0=A.cramer B+A.det • f.target:=by
  unfold C0
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have d0 (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).1
 have d1 (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).1 (C ((z i)^q)^4)
 have d2 (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).2.1
 have d3 (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).2.1 (C ((z i)^q)^2)
 have dv:f.H^3*f.roots52^6∣A.cramer C0 j:=by
  rw[Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw[Fin.prod_univ_four]
  have rhs (i:Fin 4):f.H^3*f.roots52^2∣C0 i:=fit i
  rcases hi with rfl|rfl
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠2),
     Matrix.updateCol_ne (by decide:(1:Fin 4)≠2),Matrix.updateCol_self,
     Matrix.updateCol_ne (by decide:(3:Fin 4)≠2),
     show f.H^3*f.roots52^6=f.roots52*f.roots52*(f.H^3*f.roots52^2)*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (rhs _)) (d3 _)
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠3),
     Matrix.updateCol_ne (by decide:(1:Fin 4)≠3),
     Matrix.updateCol_ne (by decide:(2:Fin 4)≠3),Matrix.updateCol_self,
     show f.H^3*f.roots52^6=f.roots52*f.roots52*f.roots52^2*(f.H^3*f.roots52^2) by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (d2 _)) (rhs _)
 rw[cp] at dv
 change f.H^3*f.roots52^6∣A.cramer B j+A.det*f.target j at dv
 rw[eq] at dv
 obtain ⟨q,hq⟩:=dv
 rw[mul_assoc] at hq
 exact ⟨q,mul_left_cancel₀ (pow_ne_zero 3 f.hn) hq⟩
private theorem cramerV64 (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4→K) (hz:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (B:Fin 4→K[X]) (fit:∀i,f.H^3∣B i+A i ⬝ᵥ f.target)
  (j:Fin 4) (hi:j=0∨j=1) (u:K[X]) (eq:A.cramer B j+A.det*f.target j=f.H^3*u):
  f.roots52^5∣u:=by
 let C0:=B+A *ᵥ f.target
 have cp:A.cramer C0=A.cramer B+A.det • f.target:=by
  unfold C0
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have d0 (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).1
 have d1 (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).1 (C ((z i)^q)^4)
 have d2 (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).2.1
 have d3 (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).2.1 (C ((z i)^q)^2)
 have dv:f.H^3*f.roots52^5∣A.cramer C0 j:=by
  rw[Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw[Fin.prod_univ_four]
  have rhs (i:Fin 4):f.H^3∣C0 i:=fit i
  rcases hi with rfl|rfl
  ·rw[Matrix.updateCol_self,Matrix.updateCol_ne (by decide:(1:Fin 4)≠0),
     Matrix.updateCol_ne (by decide:(2:Fin 4)≠0),Matrix.updateCol_ne (by decide:(3:Fin 4)≠0),
     show f.H^3*f.roots52^5=f.H^3*f.roots52*f.roots52^2*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (rhs _) (d1 _)) (d2 _)) (d3 _)
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠1),Matrix.updateCol_self,
     Matrix.updateCol_ne (by decide:(2:Fin 4)≠1),Matrix.updateCol_ne (by decide:(3:Fin 4)≠1),
     show f.H^3*f.roots52^5=f.roots52*f.H^3*f.roots52^2*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (rhs _)) (d2 _)) (d3 _)
 rw[cp] at dv
 change f.H^3*f.roots52^5∣A.cramer B j+A.det*f.target j at dv
 rw[eq] at dv
 obtain ⟨q,hq⟩:=dv
 rw[mul_assoc] at hq
 exact ⟨q,mul_left_cancel₀ (pow_ne_zero 3 f.hn) hq⟩
private theorem detFence52 (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4→K) (hz:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (bd:∀ i j,(A i j).natDegree≤352548)
  (col:∀ i j,j=0∨j=1 → (A i j).natDegree≤f.H.natDegree-1744604) :
  f.roots52^6∣A.det:=by
 have d0 (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).1
 have d1 (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).1 (C ((z i)^q)^4)
 have d2 (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).2.1
 have d3 (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).2.1 (C ((z i)^q)^2)
 rw[Matrix.det_apply',show f.roots52^6=f.roots52*f.roots52*f.roots52^2*f.roots52^2 by ring]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[Fin.prod_univ_four]
 exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (d2 _)) (d3 _)
private theorem detTwo52 (A:Matrix (Fin 4) (Fin 4) K[X]) (r s:ℕ)
  (bd:∀ i j,(A i j).natDegree≤ s)
  (col:∀ i j,j=0∨j=1 → (A i j).natDegree≤ r) :
  A.det.natDegree≤ r+r+s+s:=by
 have w:∀ i j,(A i j).natDegree≤(![r,r,s,s]:Fin 4→ℕ) j:=by
  intro i j
  fin_cases j
  ·exact col _ _ (.inl rfl)
  ·exact col _ _ (.inr rfl)
  ·exact bd _ _
  ·exact bd _ _
 have h:=det_degree A _ w
 simpa [Fin.sum_univ_four] using h
private theorem detNarrow52 (A:Matrix (Fin 4) (Fin 4) K[X])
  (bd:∀ i j,(A i j).natDegree≤352548)
  (col:∀ i j,j=0∨j=1 → (A i j).natDegree≤f.H.natDegree-1744604) :
  A.det.natDegree+4194304≤1410192+2*f.H.natDegree:=by
 have b:=detTwo52 A _ _ bd col
 have hd:=f.hd
 omega
private theorem detLocal52 (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4→K) (hz:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (bd:∀ i j,(A i j).natDegree≤352548)
  (col:∀ i j,j=0∨j=1 → (A i j).natDegree≤f.H.natDegree-1744604) :
  A.det.natDegree+4194304≤4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree+2*f.H.natDegree:=by
 have w:∀ i j,(A i j).natDegree≤(min 318851 (314500+f.roots52.natDegree/5))+f.roots52.natDegree:=by
  intro i j
  obtain ⟨_,_,a,b⟩:=f.rootRows52 _ (hz i)
  rw[e i]
  fin_cases j
  ·exact a
  ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact a)
  ·exact b
  ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact b)
 have c (i j:Fin 4) (u:j=0∨j=1):(A i j).natDegree≤
    (min 318851 (314500+f.roots52.natDegree/5))+f.roots52.natDegree+f.H.natDegree-2097152:=by
  have da:=(f.support53 _ (hz i))
  rw[e i]
  rcases u with rfl|rfl
  ·change (f.a (z i)).natDegree≤_;omega
  change (C ((z i)^q)^4*f.a (z i)).natDegree≤_
  apply natDegree_mul_le.trans
  rw[←map_pow,natDegree_C,zero_add]
  omega
 have b:=detTwo52 A _ _ w c
 have:=f.hd
 omega
structure Span47.Initial52 {S:Finset K} {q:ℕ} {f:Family47 S q} (s:f.Span47):Prop where
 triple52:f.roots52^6∣s.D
 narrow52:s.D.natDegree+4194304≤1410192+2*f.H.natDegree
 local52:s.D.natDegree+4194304≤4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree+2*f.H.natDegree
 vroot64:∀i,f.roots52^5∣s.v i
 uroot53:∀i,f.roots52^6∣s.u i
 udeg53:∀i,(s.U i).natDegree+4194304≤2097148+4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree+2*f.H.natDegree
 vdeg60:∀i,(s.V i).natDegree≤2097148+4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree+f.H.natDegree
theorem span47 (no: ¬f.Dependent):∃s:f.Span47,s.Initial52:=by
 obtain ⟨A,an,rows⟩:=f.select_rows no
 choose z hz e using rows
 let B:Fin 4→K[X]:=fun i=> f.c (z i)
 have bd: ∀ i j,(A i j).natDegree≤352548:=by
  intro i j
  rw[e i]
  exact f.row_degree _ (hz i) _
 have fit: ∀ i,f.H^3∣B i+A i ⬝ᵥ f.target:=by
  intro i
  rw[e i]
  exact f.row_fit _ (hz i)
 have full67:∀i,f.H^3*f.roots52^2∣B i+A i ⬝ᵥ f.target:=by
  intro i
  rw[e i]
  exact f.rowJet67 _ (hz i)
 have col (i j:Fin 4) (low:j=0∨j=1):
   (A i j).natDegree≤f.H.natDegree-1744604:=by
  have lim:=f.support (z i) (hz i)
  rw[e i]
  rcases low with rfl|rfl
  ·change (f.a (z i)).natDegree≤_
   omega
  ·change (C ((z i)^q)^4*f.a (z i)).natDegree≤_
   apply natDegree_mul_le.trans
   rw[←map_pow,natDegree_C,zero_add]
   omega
 have uc (j:Fin 4) (hi:j=2∨j=3):
   (A.cramer B j).natDegree+4194304≤3507340+3*f.H.natDegree:=by
  let load:Fin 4→ℕ:=fun l=> if l=j then 2449696+f.H.natDegree
   else if l=0∨l=1 then f.H.natDegree-1744604 else 352548
  have db (i l:Fin 4):((A.updateCol j B) i l).natDegree≤load l:=by
   by_cases eq:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact (f.cf _ (hz i)).trans (by simp[load])
   rw[Matrix.updateCol_ne eq]
   dsimp only[load]
   rw[ite_eq_right eq]
   split
   ·exact col _ _ (by assumption)
   ·exact bd _ _
  rw[Matrix.cramer_apply]
  have v:=det_degree _ load db
  have hd:=f.hd
  rcases hi with rfl|rfl<;>simp[load,Fin.sum_univ_four] at v<;>omega
 have uc53 (j:Fin 4) (hi:j=2∨j=3) (U:K[X]) (eq:f.H*U=A.cramer B j):
   U.natDegree+4194304≤2097148+4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree+2*f.H.natDegree:=by
  let m:=(min 318851 (314500+f.roots52.natDegree/5))+f.roots52.natDegree
  let load:Fin 4→ℕ:=fun l=> if l=j then 2097148+(min 318851 (314500+f.roots52.natDegree/5))+f.roots52.natDegree+f.H.natDegree
   else if l=0∨l=1 then f.H.natDegree+m-2097152 else m
  have db (i l:Fin 4):((A.updateCol j B) i l).natDegree≤load l:=by
   by_cases eq:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact (f.cf60 _ (hz i)).trans (by simp[load])
   rw[Matrix.updateCol_ne eq,e i]
   have da:(f.a (z i)).natDegree≤f.H.natDegree+m-2097152:=by
    have:=f.support53 _ (hz i)
    unfold m
    omega
   have db':(f.b (z i)).natDegree≤m:=(f.rootRows52 _ (hz i)).2.2.2
   dsimp only[load]
   rw[ite_eq_right eq]
   fin_cases l<;>simp[row,-map_pow]
   ·exact da
   ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact da)
   ·exact db'
   ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact db')
  have hd:=f.hd
  by_cases un:U=0
  ·rw[un,natDegree_zero];omega
  rw[Matrix.cramer_apply] at eq
  have v:=det_degree _ load db
  rw[←eq,natDegree_mul f.hn un] at v
  rcases hi with rfl|rfl<;>simp[load,m,Fin.sum_univ_four] at v<;>omega
 have vc60 (j:Fin 4):(A.cramer B j).natDegree≤2097148+4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree+f.H.natDegree:=by
  rw[Matrix.cramer_apply]
  apply (det_degree _ (fun i=> if i=j then 2097148+(min 318851 (314500+f.roots52.natDegree/5))+f.roots52.natDegree+f.H.natDegree else (min 318851 (314500+f.roots52.natDegree/5))+f.roots52.natDegree) ?_).trans
  ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
  intro i l
  by_cases eq:l=j
  ·subst l
   rw[ite_eq_left rfl,Matrix.updateCol_self]
   exact f.cf60 _ (hz i)
  rw[ite_eq_right eq,Matrix.updateCol_ne eq,e i]
  have a:=(f.rootRows52 _ (hz i)).2.2.1
  have b:=(f.rootRows52 _ (hz i)).2.2.2
  fin_cases l<;>simp[row,-map_pow]
  ·exact a
  ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact a)
  ·exact b
  ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact b)
 have cap:=cramer_degree f.H.natDegree A B bd (fun i=> f.cf _ (hz i))
 have sol:=f.cramer_fit A B fit
 obtain ⟨v0,vh0⟩:=f.v_aux _ _ f.Y0 (sol 0)
 obtain ⟨v1,vh1⟩:=f.v_aux _ _ f.Y1 (sol 1)
 obtain ⟨U0,u0,uh0,ud0,ue0,coord0⟩:=f.u_aux _ _ f.Y0 (sol 2) (uc 2 (.inl rfl))
 obtain ⟨U1,u1,uh1,ud1,ue1,coord1⟩:=f.u_aux _ _ f.Y1 (sol 3) (uc 3 (.inr rfl))
 have v:=And.intro (f.detFence52 A z hz e bd col)
  (And.intro (f.detNarrow52 A bd col) (f.detLocal52 A z hz e bd col))
 refine ⟨⟨A.det,an,cap.1,![U0,U1],![A.cramer B 0,A.cramer B 1],![u0,u1],![v0,v1],?_,?_,?_,?_,?_,?_⟩ ,⟨v.1,v.2.1,v.2.2,?_,?_,?_,?_⟩⟩
 ·intro i
  have hu:=f.hu
  fin_cases i
  ·change U0.natDegree≤3507340; omega
  ·change U1.natDegree≤3507340; omega
 ·intro i;fin_cases i
  ·exact (cap.2 0).trans (Nat.add_le_add_left f.hu _)
  ·exact (cap.2 1).trans (Nat.add_le_add_left f.hu _)
 ·intro i;fin_cases i
  ·exact ud0
  ·exact ud1
 ·intro i;fin_cases i
  ·exact cap.2 0
  ·exact cap.2 1
 ·intro i;fin_cases i
  ·exact uh0
  ·exact uh1
 ·intro i;fin_cases i
  ·exact vh0
  ·exact vh1
 ·intro i;fin_cases i
  ·apply f.cramerV64 A z hz e B fit 0 (.inl rfl) v0
   change A.cramer B 0+A.det*f.Y0^4=f.H^3*v0
   rw[vh0,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  ·apply f.cramerV64 A z hz e B fit 1 (.inr rfl) v1
   change A.cramer B 1+A.det*f.Y1^4=f.H^3*v1
   rw[vh1,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
 ·intro i;fin_cases i
  ·exact f.cramerFence53 A z hz e B full67 2 (.inl rfl) u0 coord0
  ·exact f.cramerFence53 A z hz e B full67 3 (.inr rfl) u1 coord1
 ·intro i;fin_cases i
  ·exact uc53 2 (.inl rfl) U0 ue0
  ·exact uc53 3 (.inr rfl) U1 ue1
 ·intro i;fin_cases i
  ·exact vc60 0
  ·exact vc60 1
end
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
def part (A:Fin 2→K[X]) (t:K[X]):=A 0+t*A 1
theorem part_deg {A:Fin 2→K[X]} {n:ℕ} (d: ∀ i,(A i).natDegree≤ n)
  (z:K) (k:ℕ):(part A (C z^k)).natDegree≤ n:=by
 refine (natDegree_add_le _ _).trans (max_le (d 0) (natDegree_mul_le.trans ?_))
 rw[←map_pow,natDegree_C,zero_add]
 exact d 1
theorem u_part (x:K[X]):
  part s.U (x^2)=s.D*(f.Y0+x*f.Y1)^2+f.H^2*part s.u (x^2):=by
 rw[part,s.ui,s.ui,add_pow_char _ _ 2]
 simp[recv,part]
 ring
theorem v_part (x:K[X]):
  part s.V (x^4)=s.D*(f.Y0+x*f.Y1)^4+f.H^3*part s.v (x^4):=by
 rw[part,s.vi,s.vi,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 simp[recv,part]
 ring
theorem eq_row (z:K) (hz:z∈S):
  f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)=s.D*f.c z ∧
  s.D∣f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2):=by
 obtain ⟨J,fit⟩:=f.fit z hz
 let R:=f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)
 let r:=f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2)
 have e:R+s.D*f.c z=f.H^3*(r+s.D*J):=by
  unfold R r
  rw[s.u_part,s.v_part]
  linear_combination s.D*fit
 have E:r+s.D*J=0:=by
  by_contra n
  have d:=congrArg natDegree e
  rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
  have d1:=((natDegree_add_le _ _).trans (max_le_max
    (natDegree_mul_le.trans (Nat.add_le_add (f.ad _ hz) (part_deg s.vd (z^q) 4)))
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add f.hu (f.bd _ hz))) (part_deg s.ud (z^q) 2)))))
  have d2:=(natDegree_add_le R (s.D*f.c z)).trans (max_le_max d1
    (natDegree_mul_le.trans (Nat.add_le_add s.dd (f.cd z hz))))
  have:=f.hd
  omega
 rw[E,mul_zero] at e
 constructor
 ·change R=s.D*f.c z
  linear_combination e-s.D*f.c z*CharTwo.two_eq_zero (R:=K[X])
 ·change s.D∣r
  exact ⟨J,by linear_combination E-s.D*J*CharTwo.two_eq_zero (R:=K[X])⟩
end
section
def W (i:Fin 2):=f.H*(s.u i)^2+s.D*s.v i
def T (i:Fin 2):=(s.D*s.u i).derivative
theorem W_eq (i:Fin 2):
  f.H^3*s.W i=(s.U i)^2+s.D*s.V i:=by
 rw[W,s.ui,s.vi,add_pow_char _ _ 2]
 linear_combination -s.D^2*(f.recv i)^4*CharTwo.two_eq_zero (R:=K[X])
theorem T_eq (i:Fin 2):
  f.H^2*s.T i=(s.D*s.U i).derivative:=by
 rw[s.ui,show s.D*(s.D*(f.recv i)^2+f.H^2*s.u i)=
   (s.D*f.recv i)^2+f.H^2*(s.D*s.u i) by ring,derivative_add,derivative_square,
   derivative_mul,derivative_square,zero_mul,zero_add,zero_add]
 rfl
theorem T_flat (i:Fin 2):(s.T i).derivative=0:=derivative_twice_zero _
theorem W_narrow52 (root:s.Initial52) (i:Fin 2):(s.W i).natDegree≤723228:=by
 by_cases n:s.W i=0
 ·simp[n]
 have d:=congrArg natDegree (s.W_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b1:=s.sharpU i
 have up:=f.hu
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have:=s.sharpV i
 have:=root.narrow52
 have:=f.hd
 omega
theorem W_local54 (root:s.Initial52) (i:Fin 2):(s.W i).natDegree≤8*(min 318851 (314500+f.roots52.natDegree/5))+8*f.roots52.natDegree-2097156:=by
 by_cases n:s.W i=0
 ·simp[n]
 have d:=congrArg natDegree (s.W_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b1:=root.udeg53 i
 have up:=f.hu
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have:=root.vdeg60 i
 have:=root.local52
 omega
theorem T_deg (i:Fin 2) (n:s.T i≠0):
  (s.T i).natDegree+686965≤ s.D.natDegree:=by
 have d:=congrArg natDegree (s.T_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_derivative_le (s.D*s.U i)
 have b1:=s.sharpU i
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.U i)
 have:=f.hd
 omega
theorem T_exact64 (root:s.Initial52) (i:Fin 2) (n:s.T i≠0):
  (s.T i).natDegree+2097157≤s.D.natDegree+4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree:=by
 have d:=congrArg natDegree (s.T_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_derivative_le (s.D*s.U i)
 have b1:=root.udeg53 i
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.U i)
 have:=f.hd
 omega
theorem T_sieve53 (root:s.Initial52) (i:Fin 2):f.roots52^12∣s.T i:=by
 have fl:(f.roots52^12).derivative=0:=by
  rw[show (12:ℕ)=6*2 from rfl,pow_mul,derivative_square]
 have v:f.roots52^12∣s.D*s.u i:=by
  rw[show f.roots52^12=f.roots52^6*f.roots52^6 by ring]
  exact mul_dvd_mul root.triple52 (root.uroot53 i)
 obtain ⟨p,e⟩:=v
 rw[T,e,derivative_mul,fl,zero_mul,zero_add]
 exact dvd_mul_right _ _
theorem W_pair (root:s.Initial52) (i j:Fin 2):
  s.W i*(s.T j)^2=s.W j*(s.T i)^2:=by
 have dvd:s.D*f.roots52^28∣s.W i*(s.T j)^2+s.W j*(s.T i)^2:=by
  let V:=s.v i*(s.T j)^2+s.v j*(s.T i)^2+
   f.H*s.D*((s.u i)^2*(s.u j).derivative^2+(s.u j)^2*(s.u i).derivative^2)
  have q:s.W i*(s.T j)^2+s.W j*(s.T i)^2=s.D*V:=by
   unfold V W T
   rw[derivative_mul,derivative_mul,add_pow_char _ _ 2,add_pow_char _ _ 2]
   linear_combination f.H*(s.u i)^2*(s.u j)^2*s.D.derivative^2*CharTwo.two_eq_zero (R:=K[X])
  have sq (k:Fin 2):f.roots52^24∣(s.T k)^2:=by
   rw[show (24:ℕ)=12*2 from rfl,pow_mul]
   exact pow_dvd_pow_of_dvd (s.T_sieve53 root k) 2
  have esc (k l:Fin 2):f.roots52^24∣(s.u k)^2*(s.u l).derivative^2:=by
   obtain ⟨p,hp⟩:=root.uroot53 k
   obtain ⟨q,hq⟩:=root.uroot53 l
   have hd:(f.roots52^6).derivative=0:=by
    rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
   rw[hp,hq,derivative_mul,hd,zero_mul,zero_add]
   exact ⟨p^2*q.derivative^2,by ring⟩
  have vsq (k l:Fin 2):f.roots52^28∣s.v k*(s.T l)^2:=by
   rw[show f.roots52^28=f.roots52^4*f.roots52^24 by ring]
   exact mul_dvd_mul ((pow_dvd_pow _ (by decide:(4:ℕ)≤5)).trans (root.vroot64 k)) (sq l)
  rw[q]
  exact mul_dvd_mul_left _ (dvd_add (dvd_add (vsq i j) (vsq j i))
   (by
    rw[show f.roots52^28=f.roots52^4*f.roots52^24 by ring]
    exact mul_dvd_mul (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:(4:ℕ)≤6)).trans root.triple52) _) (dvd_add (esc i j) (esc j i))))
 have nz:f.roots52^28≠0:=by
  have r:f.roots52≠0:=by
   intro h
   have:=root.triple52
   rw[h,zero_pow (by decide:6≠0),zero_dvd_iff] at this
   exact s.dn this
  exact pow_ne_zero 28 r
 have hd:=natDegree_mul s.dn nz
 rw[natDegree_pow] at hd
 have less (x y:Fin 2):
   (s.W x*(s.T y)^2).natDegree< (s.D*f.roots52^28).natDegree∨s.W x*(s.T y)^2=0:=by
  by_cases h:s.T y=0
  ·right;simp[h]
  left
  have d:=natDegree_mul_le (p:=s.W x) (q:=(s.T y)^2)
  rw[natDegree_pow] at d
  have:=s.W_narrow52 root x
  have:=s.T_exact64 root y h
  have:=root.local52
  have:=s.W_local54 root x
  have:=f.hu
  omega
 by_cases h:s.T i=0∧s.T j=0
 ·simp[h]
 have pos:0< s.D.natDegree:=by
  by_cases n:s.T i=0
  ·have:=s.T_deg j (fun e=> h ⟨n,e⟩)
   omega
  have:=s.T_deg i n
  omega
 have e:s.W i*(s.T j)^2+s.W j*(s.T i)^2=0:=by
  by_contra n
  have u (x y:Fin 2):(s.W x*(s.T y)^2).natDegree< (s.D*f.roots52^28).natDegree:=by
   rcases less x y with h|h
   ·exact h
   ·rw[h,natDegree_zero];omega
  exact (not_lt.mpr (natDegree_le_of_dvd dvd n))
   (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (u i j) (u j i)))
 linear_combination e-s.W j*(s.T i)^2*CharTwo.two_eq_zero (R:=K[X])
end
end Span47
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthMatrixJets47

section UnitPackOfFourthVAB47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
private theorem mix_dvd {D L A B:K[X]} (a:D∣A*L) (b:D∣B*L):
  D∣EuclideanDomain.gcd A B*L:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm A,mul_right_comm B]
 exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
private theorem cancel54 {D M:K[X]} (h:D∣M^2*D.derivative):D∣M*D.derivative:=by
 obtain ⟨a,e⟩:=h
 have h:=congrArg derivative e
 rw[derivative_mul,derivative_square,derivative_twice_zero,zero_mul,mul_zero,zero_add,derivative_mul] at h
 have d:D∣D.derivative*a:=by
  exact ⟨-a.derivative,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left h.symm⟩
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow,sq D,sq D.derivative,←mul_assoc,e,mul_assoc,mul_comm a]
 exact mul_dvd_mul_left _ d
private theorem lift64 {D G L x A B:K[X]} (h:D∣G*L) (xg:x∣G)
  (e:L=x^7*(D.derivative*A+D*B)):D*x^7∣G*L:=by
 obtain ⟨u,rfl⟩:=xg
 rw[e,mul_add,mul_add] at h ⊢
 have d:D∣x*u*(x^7*(D.derivative*A)):=by
  exact (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right D B) _) _)).mp h
 have t:D∣x*u*A*D.derivative:=by
  apply cancel54
  apply cancel54
  apply cancel54
  exact d.trans ⟨u^7*A^7,by ring⟩
 apply dvd_add
 ·convert mul_dvd_mul t (dvd_refl (x^7)) using 1
  ring
 exact ⟨x*u*B,by ring⟩
theorem charge (root:s.Initial52) (xh:f.roots52∣f.H) (i:Fin 2) (n:s.T i≠0) (L:K[X]) (h:s.D∣f.H*L)
  (d:s.D∣s.D.derivative^2*L)
  (eL:∃ A B:K[X],L=f.roots52^7*(s.D.derivative*A+s.D*B)) (bound:L.natDegree+2097157≤s.D.natDegree+6*f.roots52.natDegree+6*(min 318851 (314500+f.roots52.natDegree/5))):L=0:=by
 let G:=EuclideanDomain.gcd f.H (EuclideanDomain.gcd s.D (s.D.derivative^2))
 have g:s.D∣G*L:=mix_dvd h (mix_dvd (dvd_mul_right _ _) d)
 have xg:f.roots52∣G:=by
  have xd:f.roots52∣s.D:=(dvd_pow_self _ (by decide:(6:ℕ)≠0)).trans root.triple52
  have xd':f.roots52∣s.D.derivative:=by
   obtain ⟨u,hu⟩:=root.triple52
   have sq:(f.roots52^6).derivative=0:=by
    rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
   rw[hu,derivative_mul,sq,zero_mul,zero_add]
   exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  exact EuclideanDomain.dvd_gcd xh (EuclideanDomain.dvd_gcd xd (dvd_pow xd' (by decide)))
 have gs:Squarefree G:=f.hs.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
 have ge:G∣EuclideanDomain.gcd s.D (s.D.derivative^2):=EuclideanDomain.gcd_dvd_right _ _
 have gD:G∣s.D:=ge.trans (EuclideanDomain.gcd_dvd_left _ _)
 have gd:G∣s.D.derivative:=(gs.dvd_pow_iff_dvd (by decide:2≠0)).mp
   (ge.trans (EuclideanDomain.gcd_dvd_right _ _))
 have gt:G∣s.T i:=by
  rw[T,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left gD _)
 obtain ⟨r,e⟩:=(derivative_eq_zero_iff_sq _).mp (s.T_flat i)
 have gr:G∣r:=(gs.dvd_pow_iff_dvd (by decide:2≠0)).mp (e ▸ gt)
 have rn:r≠0:=by intro b;rw[e,b,zero_pow (by decide:2≠0)] at n;exact n rfl
 by_contra ln
 have rt:=s.T_sieve53 root i
 have rr:f.roots52^6∣r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,←e]
  exact rt
 obtain ⟨w,rwq⟩:=rr
 have nw:f.roots52^6*w≠0:=rwq ▸ rn
 have wn:=right_ne_zero_of_mul nw
 have fn:f.roots52≠0:=by
  intro z
  apply nw
  rw[z,zero_pow (by decide:(6:ℕ)≠0),zero_mul]
 have gv:G∣f.roots52*w:=by
  apply (gs.dvd_pow_iff_dvd (by decide:6≠0)).mp
  rw[mul_pow]
  exact gr.trans (by rw[rwq];exact mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))
 obtain ⟨A,B,ab⟩:=eL
 have b:=natDegree_le_of_dvd ((lift64 g xg ab).trans (mul_dvd_mul_right gv L)) (mul_ne_zero (mul_ne_zero fn wn) ln)
 rw[natDegree_mul (mul_ne_zero fn wn) ln,natDegree_mul fn wn,natDegree_mul s.dn (pow_ne_zero _ fn),natDegree_pow] at b
 have rd:=congrArg natDegree rwq
 rw[natDegree_mul (pow_ne_zero _ fn) wn,natDegree_pow] at rd
 have t:=s.T_exact64 root i n
 rw[e,natDegree_pow] at t
 have:=root.local52
 have:=f.hu
 omega
end
section
private theorem raw_single {a b D u v X₃:K[X]}
  (e:X₃=(D*u).derivative) (d:D∣a*v+b*u):
  D∣b*X₃+a*D.derivative*v:=by
 obtain ⟨r,h⟩:=d
 refine ⟨b*u.derivative+D.derivative*r,?_⟩
 rw[e,derivative_mul]
 linear_combination D.derivative*h
private theorem raw_move {D L r R a A H u v:K[X]} (k:K[X])
  (cop:IsCoprime D (r*R))
  (h:H*u^2+D*v=0)
  (d:D∣L*(r*R)+a*A*D.derivative*v)
  (m:D∣k*u^2):
  D∣k*L:=by
 have E:=congrArg derivative h
 rw[derivative_add,derivative_mul,derivative_square,mul_zero,add_zero,derivative_mul,
    derivative_zero] at E
 obtain ⟨x,xe⟩:=d
 obtain ⟨y,ye⟩:=m
 apply cop.dvd_of_dvd_mul_right
 refine ⟨k*x+k*a*A*v.derivative+a*A*H.derivative*y,?_⟩
 linear_combination k*xe-k*a*A*E+a*A*H.derivative*ye
theorem raw_pair {a b A B D H u v U V X₁ X₂ r R:K[X]}
  (eu:X₁=(D*u).derivative) (eU:X₂=(D*U).derivative)
  (du:D∣a*v+b*u) (dU:D∣A*V+B*U)
  (t:X₁*R=X₂*r)
  (w:(H*u^2+D*v)*R^2=(H*U^2+D*V)*r^2)
  (cr:IsCoprime D r) (cR:IsCoprime D R):
  D∣H*(b*A*X₂+B*a*X₁)∧D∣D.derivative^2*(b*A*X₂+B*a*X₁):=by
 let L:=b*A*X₂+B*a*X₁
 let x:=u*R+U*r
 let y:=v*R^2+V*r^2
 have h:H*x^2+D*y=0:=by
  unfold x y
  rw[add_pow_char _ _ 2]
  linear_combination w+(H*U^2+D*V)*r^2*CharTwo.two_eq_zero (R:=K[X])
 have d:D∣L*(r*R)+a*A*D.derivative*y:=by
  obtain ⟨l,e⟩:=raw_single eu du
  obtain ⟨m,e'⟩:=raw_single eU dU
  refine ⟨A*R^2*l+a*r^2*m,?_⟩
  unfold L y
  linear_combination A*R^2*e+a*r^2*e'+(B*a*r-b*A*R)*t
 have hx:D∣H*x^2:=⟨-y,by linear_combination h⟩
 have tx:D∣D.derivative*x:=by
  refine ⟨-(u.derivative*R+U.derivative*r),?_⟩
  rw[eu,eU,derivative_mul,derivative_mul] at t
  unfold x
  linear_combination t+(D.derivative*U+D*U.derivative)*r*CharTwo.two_eq_zero (R:=K[X])
 have dx:D∣D.derivative^2*x^2:=by
  rw[←mul_pow]
  exact dvd_pow tx (by decide)
 exact ⟨raw_move H (cr.mul_right cR) h d hx,raw_move _ (cr.mul_right cR) h d dx⟩
end
section
theorem split_pair {A B:K[X]} (n:A≠0∨B≠0):
  ∃ g r t:K[X],g≠0∧IsCoprime r t∧A=g*r∧B=g*t:=by
 let g:=EuclideanDomain.gcd A B
 have ga:g∣A:=EuclideanDomain.gcd_dvd_left _ _
 have gb:g∣B:=EuclideanDomain.gcd_dvd_right _ _
 have gn:g≠0:=by
  intro e
  rw[e,zero_dvd_iff] at ga gb
  exact n.elim (fun h=> h ga) (fun h=> h gb)
 obtain ⟨r,re⟩:=ga
 obtain ⟨t,te⟩:=gb
 refine ⟨g,r,t,gn,?_,re,te⟩
 refine ⟨EuclideanDomain.gcdA A B,EuclideanDomain.gcdB A B,?_⟩
 apply mul_left_cancel₀ gn
 have h:g=A*EuclideanDomain.gcdA A B+B*EuclideanDomain.gcdB A B:=
  EuclideanDomain.gcd_eq_gcd_ab _ _
 calc
  _=g*r*EuclideanDomain.gcdA A B+g*t*EuclideanDomain.gcdB A B:=by ring
  _=_:=by rw[←re,←te,←h,mul_one]
theorem coprime_labels {r t:K[X]} (cop:IsCoprime r t)
  {x y:K[X]} (h:IsUnit (x-y)):IsCoprime (r+x*t) (r+y*t):=by
 let g:=EuclideanDomain.gcd (r+x*t) (r+y*t)
 have ga:g∣r+x*t:=EuclideanDomain.gcd_dvd_left _ _
 have gb:g∣r+y*t:=EuclideanDomain.gcd_dvd_right _ _
 have gt:g∣t:=by
  have d:g∣(x-y)*t:=by
   rw[show (x-y)*t=(r+x*t)-(r+y*t) by ring]
   exact dvd_sub ga gb
  exact d.trans (by
   obtain ⟨a,e⟩:=h.exists_right_inv
   exact ⟨a,by rw[mul_right_comm,e,one_mul]⟩)
 have gr:g∣r:=by
  simpa only [add_sub_cancel_right] using dvd_sub ga (dvd_mul_of_dvd_right gt x)
 exact EuclideanDomain.gcd_isUnit_iff.mp (cop.isUnit_of_dvd' gr gt)
theorem good_labels {D r t:K[X]} (dn:D≠0) (cop:IsCoprime r t)
  (hq:q=1∨q=2) (S:Finset K):
  ∃ U⊆S,S.card≤ U.card+D.natDegree∧∀ z∈U,IsCoprime D (r+zc47 q z*t):=by
 classical
 let F:K→ K[X]:=fun z=> r+zc47 q z*t
 let G:K→ K[X]:=fun z=> EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have gD (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have gF (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):G z≠0:=by
  intro e
  have:=gD z
  rw[e] at this
  exact dn (zero_dvd_iff.mp this)
 have pos (z:K) (hz:z∈E):1≤(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=> gD z)
  intro z _ y _ h
  exact IsCoprime.mono (gF z) (gF y) (coprime_labels cop (zc47_unit hq h))
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _=> nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun h=> b (Finset.mem_filter.mpr ⟨a,h⟩)
end
section
def tz (z:K):=part s.T (zc47 q z)
def wz (z:K):=part s.W (zc47 q z ^2)
def uz (z:K):=part s.u (zc47 q z)
def vz (z:K):=part s.v (zc47 q z ^2)
theorem tz_eq (z:K):s.tz z=(s.D*s.uz z).derivative:=by
 rw[tz,uz,part,part,T,T,mul_add,mul_left_comm s.D (zc47 q z),
  derivative_add,derivative_mul (f:=zc47 q z),zc47,derivative_square,zero_mul,zero_add]
theorem wz_eq (z:K):s.wz z=f.H*(s.uz z)^2+s.D*s.vz z:=by
 rw[wz,uz,vz,part,part,part,W,W,add_pow_char _ _ 2]
 ring
theorem vz_dvd (z:K) (hz:z∈S):
  s.D∣f.a z*s.vz z+f.b z*s.uz z:=by
 rw[vz,uz,zc47,←pow_mul]
 exact (s.eq_row z hz).2
theorem wz_pair (root:s.Initial52) (z y:K):s.wz z*(s.tz y)^2=s.wz y*(s.tz z)^2:=by
 unfold wz tz part
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination ((zc47 q y)^2-(zc47 q z)^2)*s.W_pair root 0 1
theorem tz_degree (root:s.Initial52) (i:Fin 2) (n:s.T i≠0) (z:K):
  (s.tz z).natDegree+2097157≤ s.D.natDegree+4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree:=by
 have t:=s.T_exact64 root i n
 have d (k:Fin 2):(s.T k).natDegree≤ s.D.natDegree+4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree-2097157:=by
  by_cases h:s.T k=0
  ·simp[h]
  have:=s.T_exact64 root k h
  omega
 have h:(s.tz z).natDegree≤ s.D.natDegree+4*(min 318851 (314500+f.roots52.natDegree/5))+4*f.roots52.natDegree-2097157:=part_deg d (z^q) 2
 omega
theorem pair_linear (root:s.Initial52) (i:Fin 2) (n:s.T i≠0)
  (z y:K) (hz:z∈S) (hy:y∈S) {g r R:K[X]}
  (gn:g≠0) (tr:s.tz z=g*r) (tR:s.tz y=g*R)
  (cr:IsCoprime s.D r) (cR:IsCoprime s.D R):
  f.b z*f.a y*s.tz y=f.b y*f.a z*s.tz z:=by
 have wt:(f.H*(s.uz z)^2+s.D*s.vz z)*R^2=(f.H*(s.uz y)^2+s.D*s.vz y)*r^2:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 gn)
  rw[←s.wz_eq,←s.wz_eq,mul_assoc,mul_assoc,mul_comm (R^2),mul_comm (r^2),
    ←mul_pow,←mul_pow,←tr,←tR]
  exact s.wz_pair root z y
 have p:=raw_pair (s.tz_eq z) (s.tz_eq y) (s.vz_dvd z hz) (s.vz_dvd y hy)
  (show s.tz z*R=s.tz y*r by rw[tr,tR];ring) wt cr cR
 have cap:(f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z).natDegree+2097157≤s.D.natDegree+6*f.roots52.natDegree+6*(min 318851 (314500+f.roots52.natDegree/5)):=by
  have d (a b:K) (ha:a∈S) (hb:b∈S):
    (f.b a*f.a b*s.tz b).natDegree+2097157≤s.D.natDegree+6*f.roots52.natDegree+6*(min 318851 (314500+f.roots52.natDegree/5)):=by
   have m:=natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add (f.rootRows52 _ ha).2.2.2 (f.rootRows52 _ hb).2.2.1))
     (le_refl (s.tz b).natDegree))
   have:=s.tz_degree root i n b
   omega
  have u:=d z y hz hy
  have v:=d y z hy hz
  have b:=natDegree_add_le (f.b z*f.a y*s.tz y) (f.b y*f.a z*s.tz z)
  omega
 obtain ⟨a,ea⟩:f.roots52^3∣f.b z*f.a y:=by
  rw[pow_succ]
  exact mul_dvd_mul (f.rootRows52 z hz).2.1 (f.rootRows52 y hy).1
 obtain ⟨b,eb⟩:f.roots52^3∣f.b y*f.a z:=by
  rw[pow_succ]
  exact mul_dvd_mul (f.rootRows52 y hy).2.1 (f.rootRows52 z hz).1
 refine (eq_neg_of_add_eq_zero_left (s.charge root (f.rootsHigh64 z hz) i n _ p.1 p.2 ?_ cap)).trans (CharTwo.neg_eq _)
 have uz (k:K):f.roots52^4∣s.uz k:=by
  apply (pow_dvd_pow _ (by decide:(4:ℕ)≤6)).trans
  exact dvd_add (root.uroot53 0) (dvd_mul_of_dvd_right (root.uroot53 1) _)
 obtain ⟨c,ec⟩:=uz y
 obtain ⟨d,ed⟩:=uz z
 refine ⟨a*c+b*d,a*c.derivative+b*d.derivative,?_⟩
 rw[ea,eb,s.tz_eq,s.tz_eq,ec,ed]
 simp only[derivative_mul,derivative_fourth,zero_mul,zero_add]
 ring
end
end Span47
end
section
def restrict {U:Finset K} (sub:U⊆S):Family47 U q:=
 ⟨f.a,f.b,f.c,f.H,f.Y0,f.Y1,f.hn,f.hd,f.hu,f.hs,
  fun z hz=> f.an z (sub hz),fun z hz=> f.ad z (sub hz),
  fun z hz=> f.bd z (sub hz),fun z hz=> f.cd z (sub hz),
  fun z hz=> f.cf z (sub hz),fun z hz=> f.fit z (sub hz),fun z hz=> f.support z (sub hz),fun z hz=> f.noRoot z (sub hz),
  f.roots52,fun z hz=> f.rootRows52 z (sub hz),fun z hz=> f.support53 z (sub hz),fun z hz=> f.cf60 z (sub hz),fun z hz=>f.rootsHigh64 z (sub hz),fun z hz=>f.fit67 z (sub hz)⟩
namespace Span47
variable {f} (s:f.Span47)
theorem linear_restrict (root:s.Initial52) (hq:q=1∨q=2) (hs:1410193≤ S.card)
  (i:Fin 2) (n:s.T i≠0):
  ∃ U:Finset K,∃ sub:U⊆S,S.card≤ U.card+1410192∧(f.restrict sub).Linear:=by
 have someT:s.T 0≠0∨s.T 1≠0:=by
  fin_cases i
  ·exact Or.inl n
  ·exact Or.inr n
 obtain ⟨g,r,t,gn,cop,e,e'⟩:=split_pair someT
 have tr (z:K):s.tz z=g*(r+zc47 q z*t):=by
  rw[tz,part,e,e'];ring
 obtain ⟨U,sub,large,cr⟩:=good_labels s.dn cop hq S
 have hd:=s.dd
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< U.card)
 have yn:s.tz y≠0:=by
  rw[tr]
  apply mul_ne_zero gn
  intro h
  have d:=cr y hy
  rw[h] at d
  have a:=d.isUnit_of_dvd (dvd_zero _)
  have b:=natDegree_le_of_dvd (a.dvd:s.D∣(1:K[X])) one_ne_zero
  rw[natDegree_one] at b
  have:=s.T_deg i n
  omega
 refine ⟨U,sub,by omega,f.b y*s.T 0,f.b y*s.T 1,f.a y*s.tz y,
  mul_ne_zero (f.an _ (sub hy)) yn,?_⟩
 intro z hz
 change f.a z*(f.b y*s.T 0+zc47 q z*(f.b y*s.T 1))=f.b z*(f.a y*s.tz y)
 have w:=s.pair_linear root i n z y (sub hz) (sub hy) gn (tr z) (tr y) (cr z hz) (cr y hy)
 unfold tz part at w
 rw[tz,part]
 linear_combination -w
end Span47
end
section
noncomputable def msg (z:K):=f.Y0+C (z^q)*f.Y1
structure Rich where
 l:K[X]
 hl:f.H*l=Ndom
 ld:l.natDegree≤78697
 P:K→K[X]
 J:K→K[X]
 pd: ∀ z∈S,(P z).natDegree≤1048575
 jd: ∀ z∈S,f.H.natDegree≤(J z).natDegree+619692
 jh: ∀ z∈S,J z∣f.H
 jy: ∀ z∈S,J z∣P z+f.msg z
 fp: ∀ z∈S,J z^3∣f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z
 fn: ∀ z∈S,f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z≠0
 M0:K→K[X]
 M1:K→K[X]
 M2:K→K[X]
 md0: ∀ z∈S,(M0 z).natDegree≤5595422
 md1: ∀ z∈S,(M1 z).natDegree≤3498272
 md2: ∀ z∈S,(M2 z).natDegree≤1401122
 flat0: ∀ z∈S,(M0 z).derivative=0
 flat1: ∀ z∈S,(M1 z).derivative=0
 flat2: ∀ z∈S,(M2 z).derivative=0
 m1: ∀ z∈S,f.H^2∣M1 z+(f.H*f.b z*f.msg z).derivative
 m0: ∀ z∈S,f.H^4∣M0 z+M1 z*(f.msg z)^2+M2 z*(f.msg z)^4+
   ((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z).derivative
 tight54: ∀ z∈S,(M0 z).natDegree+(2097152-f.H.natDegree)≤5595422 ∧
  (M1 z).natDegree+(2097152-f.H.natDegree)≤3498272 ∧
  (M2 z).natDegree+(2097152-f.H.natDegree)≤1401122
def Rich.restrict {f:Family47 S q} (r:f.Rich) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).Rich:=
 ⟨r.l,r.hl,r.ld,r.P,r.J,fun z hz=> r.pd z (sub hz),fun z hz=> r.jd z (sub hz),
  fun z hz=> r.jh z (sub hz),fun z hz=> r.jy z (sub hz),fun z hz=> r.fp z (sub hz),
  fun z hz=> r.fn z (sub hz),r.M0,r.M1,r.M2,fun z hz=> r.md0 z (sub hz),
  fun z hz=> r.md1 z (sub hz),fun z hz=> r.md2 z (sub hz),
  fun z hz=> r.flat0 z (sub hz),fun z hz=> r.flat1 z (sub hz),
  fun z hz=> r.flat2 z (sub hz),fun z hz=> r.m1 z (sub hz),fun z hz=> r.m0 z (sub hz),fun z hz=>r.tight54 z (sub hz)⟩
end
section
private theorem deriv_dvd47 {x p:K[X]} (f:x.derivative=0) (h:x∣p):x∣p.derivative:=by
 obtain ⟨r,e⟩:=h
 rw[e,derivative_mul,f,zero_mul,zero_add]
 exact dvd_mul_right _ _
theorem lift47 {x y Yp a b c p0 p1 p2:K[X]} (dy:x∣Yp-y)
  (base:x^3∣a*y^4+b*y^2+c) (mid:x∣b)
  (small:x^2∣p1+(b*y).derivative)
  (big:x^4∣p0+p1*y^2+p2*y^4+((a*y^4+b*y^2+c)*y).derivative):
  x^3∣c+a*Yp^4+b*Yp^2∧x^2∣p1+(b*Yp).derivative ∧
  x^4∣p0+p1*Yp^2+p2*Yp^4+((a*Yp^4+b*Yp^2+c)*Yp).derivative:=by
 let w:=Yp-y
 have ep:Yp=y+w:=by unfold w;ring
 have x2:x^2∣w^2:=pow_dvd_pow_of_dvd dy _
 have x4:x^4∣w^4:=pow_dvd_pow_of_dvd dy _
 have b2:x^2∣(b*w).derivative:=
  deriv_dvd47 (derivative_square _) (by rw[sq];exact mul_dvd_mul mid dy)
 have ex:a*Yp^4+b*Yp^2+c=a*y^4+b*y^2+c+a*w^4+b*w^2:=by
  rw[ep,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 refine ⟨?_,?_,?_⟩
 ·rw[show c+a*Yp^4+b*Yp^2=a*Yp^4+b*Yp^2+c by ring,ex]
  exact dvd_add (dvd_add base (dvd_mul_of_dvd_right
    ((pow_dvd_pow x (by decide:3≤4)).trans x4) _)) (by rw[pow_succ' x 2];exact mul_dvd_mul mid x2)
 ·rw[ep,mul_add,derivative_add,←add_assoc]
  exact dvd_add small b2
 have xw:x^4∣((a*y^4+b*y^2+c)*w).derivative:=
  deriv_dvd47 (derivative_fourth _) (by rw[pow_succ x 3];exact mul_dvd_mul base dy)
 have xP:x^4∣(p2+(a*Yp).derivative)*w^4:=dvd_mul_of_dvd_right x4 _
 have xs:x^4∣(p1+(b*y).derivative+(b*w).derivative)*w^2:=by
  rw[show (4:ℕ)=2+2 from rfl,pow_add]
  exact mul_dvd_mul (dvd_add small b2) x2
 have h:=dvd_add (dvd_add (dvd_add big xw) xP) xs
 convert h using 1
 rw[ex,ep,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 rw[show (2:ℕ)^2=4 from rfl]
 simp only[derivative_add,derivative_mul,derivative_square,derivative_fourth,
  zero_mul,mul_zero,zero_add,add_zero]
 ring
end
section
noncomputable def Mi (D:KerD45Data) (i:Fin 3):=(D.Pj i).comp (X^2)
theorem jet_at47 (D:KerD45Data) (i:I) (hi:2≤ D.k i) (Yp:K[X])
  (ey:Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2 ∧
  (X-C (BinaryIRSProfile.domain i))^2∣Mi D 1+(D.gj 1*Yp).derivative ∧
  (X-C (BinaryIRSProfile.domain i))^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
    ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative:=by
 let x:=BinaryIRSProfile.domain i
 let π:=X-C x
 let y:=D.y i
 have ep:π∣Yp-C y:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_sub,eval_C,ey,sub_self])
 have b:π∣D.gj 1:=dvd_iff_isRoot.mpr (native_middle_root_of_high_site i hi)
 have c:π^3∣D.gj 2*C y^4+D.gj 1*C y^2+D.gj 0:=
  (pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans (recv47 D i)
 apply lift47 ep c b
 ·have u:π^2∣(D.A0sh y 1).comp (X^2):=(pow_dvd_comp_X_sq_iff _ x 1).mpr
   ((pow_dvd_pow _ (show 1≤ D.k i-(1:Fin 3).val by norm_num;omega)).trans (D.local_shifted_ords i 1).1)
  convert u using 1
  rw[derivative_mul,derivative_C,mul_zero,add_zero,gj_derivative]
  simp[A0sh,Bsh,Mi,y]
  ring
 ·have u:π^4∣(D.A0sh y 0).comp (X^2):=(pow_dvd_comp_X_sq_iff _ x 2).mpr
   ((pow_dvd_pow _ (show 2≤ D.k i-(0:Fin 3).val by norm_num;omega)).trans (D.local_shifted_ords i 0).1)
  convert u using 1
  simp only[derivative_mul,derivative_add,derivative_fourth,derivative_square,
   derivative_C,mul_zero,add_zero,gj_derivative]
  simp[A0sh,Bsh,Mi,y]
  ring
theorem loc_squarefree47 (A:Finset I):Squarefree (loc A):=by
 intro x div
 obtain ⟨r,h⟩:=div
 have xh:loc A∣(x*r)^2:=⟨r,by rw[h];ring⟩
 obtain ⟨p,hp⟩:=loc_sq _ _ xh
 have n:x*r≠0:=by
  intro e
  apply loc_nonzero A
  rw[h,mul_assoc,e,mul_zero]
 have e:x*p=1:=by
  apply mul_left_cancel₀ n
  rw[mul_one,show x*r*(x*p)=loc A*p by rw[h];ring]
  exact hp.symm
 exact ⟨⟨x,p,e,by rw[mul_comm,e]⟩,rfl⟩
end
section
def Wide:Prop:= ∀z∈S,209657≤(denominator (f.a z)).natDegree
theorem Wide.restrict {f:Family47 S q} (w:f.Wide) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).Wide:=fun z hz=> w z (sub hz)
end
section
def Wider:Prop:= ∀z∈S,209657≤(denominator (f.a z)).natDegree
theorem Wider.restrict {f:Family47 S q} (w:f.Wider) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).Wider:=fun z hz=> w z (sub hz)
def Seed47:Prop:=
 ∀ (T:Finset K),T⊆S→85≤ T.card → ∀ A:K[X],
  (∀z∈T,A∣f.a z) → ∀z∈S,A∣f.a z
def Hard:Prop:=f.Wide∧f.Seed47∧∃ r:f.Rich,∀z∈S,f.b z≠0 ∧
 ∃ D:KerD45Data,∃ _s:KerD45Syzygy D,
  f.a z=D.gj 2∧f.H*f.b z=D.gj 1∧f.c z=D.gj 0∧f.H=loc (nativeHighSites D) ∧
  (cost D+(D.n0+D.n1)≤352548∧100*cost D+200*(D.n0+D.n1)≤36705000 ∧
   (4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1057644+(denominator (D.gj 2)).natDegree ∧
     (4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree ∨
       7*(cost D+(D.n0+D.n1))≤1420300+3*(denominator (D.gj 2)).natDegree))∧
   1000*cost D+1286*(2*D.n0+D.n1)≤312258000+1210*D.n3∧
   cost D+(D.n0+D.n1)≤89350+(denominator (D.gj 2)).natDegree)∧D.n0+D.n1≤78697 ∧
  r.M0 z=Mi D 0∧r.M1 z=Mi D 1∧r.M2 z=Mi D 2∧D.a3=D.n3
theorem Hard.restrict {f:Family47 S q} (h:f.Hard) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).Hard:=by
 obtain ⟨wide,seed,r,hard⟩:=h
 refine ⟨wide.restrict sub,?_,r.restrict sub,fun z hz=> hard z (sub hz)⟩
 intro T t n A all z hz
 exact seed T (Finset.Subset.trans t sub) n A all z (sub hz)
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace Family47
namespace V47
abbrev Vec:=Bool→K[X]
abbrev Mat:=Bool→Bool→K[X]
def ht (p:Vec):ℕ:=max (p false).natDegree (p true).natDegree
def prim (p:Vec):Prop:=IsCoprime (p false) (p true)
noncomputable def det (p d:Vec):=p true*d false+p false*d true
noncomputable def sq (p:Vec):Vec:=fun i=> p i^2
noncomputable def col (M:Mat) (j:Bool):Vec:=fun i=> M i j
noncomputable def atx (p:Vec) (x:K[X]):K[X]:=p false+x*p true
theorem at_le (p:Vec) (i:Bool):(p i).natDegree≤ ht p:=by
 cases i
 ·exact le_max_left ..
 ·exact le_max_right ..
theorem le_ht {p:Vec} {n:ℕ} (h: ∀ i,(p i).natDegree≤ n):ht p≤ n:=
 max_le (h false) (h true)
theorem ach (p:Vec): ∃ i,(p i).natDegree=ht p:=by
 unfold ht
 rcases le_total (p false).natDegree (p true).natDegree with h|h
 ·exact ⟨true,(max_eq_right h).symm⟩
 ·exact ⟨false,(max_eq_left h).symm⟩
theorem prim.live {p:Vec} (a:prim p): ∃ i,p i≠0∧(p i).natDegree=ht p:=by
 obtain ⟨i,h⟩:=ach p
 by_cases n:p i≠0
 ·exact ⟨i,n,h⟩
 have ez:ht p=0:=by rw[←h,not_ne_iff.mp n,natDegree_zero]
 have yes: ∃ k,p k≠0:=by
  by_contra! no
  obtain ⟨s,t,e⟩:=a
  simp[no] at e
 obtain ⟨k,y⟩:=yes
 exact ⟨k,y,le_antisymm (at_le _ _) (by rw[ez];omega)⟩
theorem ht_sq (p:Vec):ht (sq p)=2*ht p:=by
 unfold ht sq
 simp only[natDegree_pow]
 omega
theorem prim.squared {p:Vec} (a:prim p):prim (sq p):=by
 exact IsCoprime.pow a
theorem prim.remove {p:Vec} (cp:prim p) {z u:K[X]}
  (h: ∀ i,z∣p i*u):z∣u:=by
 obtain ⟨s,t,e⟩:=cp
 have f:=dvd_add (dvd_mul_of_dvd_right (h false) s) (dvd_mul_of_dvd_right (h true) t)
 rw[←mul_assoc,←mul_assoc,←add_mul,e,one_mul] at f
 exact f
theorem prim.factor {p d:Vec} (cp:prim p) (e:det p d=0):
  ∃ r:K[X],∀ i,d i=p i*r:=by
 obtain ⟨s,t,one⟩:=cp
 have cr:p true*d false=p false*d true:=by
  unfold det at e
  simpa [CharTwo.sub_eq_add] using sub_eq_zero.mp (show p true*d false-p false*d true=0 by rw[CharTwo.sub_eq_add];exact e)
 refine ⟨s*d false+t*d true,?_⟩
 rintro (_|_)
 ·linear_combination -(d false)*one+t*cr
 ·linear_combination -(d true)*one-s*cr
theorem prim.reduced (p:Vec) (nz:p false≠0∨p true≠0):
  ∃ e:K[X],∃ r:Vec,e≠0∧(∀i,p i=e*r i)∧prim r∧e.natDegree+ht r=ht p:=by
 obtain ⟨e,a,b,en,af,at',cop⟩:=reduce47 _ _ nz
 let r:Vec:=fun i=> if i then b else a
 have rr (i:Bool):p i=e*r i:=by cases i;exact af;exact at'
 have cp:prim r:=cop
 obtain ⟨i,ni,hi⟩:=cp.live
 refine ⟨e,r,en,rr,cp,le_antisymm ?_ (le_ht ?_)⟩
 ·rw[←hi,←natDegree_mul en ni,←rr]
  exact at_le _ _
 ·intro j
  rw[rr]
  exact natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)
theorem det_deg (p d:Vec):(det p d).natDegree≤ ht p+ht d:=by
 unfold det
 apply (natDegree_add_le _ _).trans
 exact max_le (natDegree_mul_le.trans (Nat.add_le_add (at_le _ _) (at_le _ _)))
  (natDegree_mul_le.trans (Nat.add_le_add (at_le _ _) (at_le _ _)))
end V47
section
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
section
noncomputable def msg47 (f:Family47 S q):Vec:=fun i=> if i then f.Y1 else f.Y0
noncomputable def CM47 (t:Pack47 f False):Mat:=
 fun i j=> if i then (if j then t.c₃ else t.c₂) else (if j then t.c₁ else t.c₀)
structure Duo47 (f:Family47 S q) where
 t:Pack47 f False
 e:K[X]
 g:K[X]
 p:Vec
 d:Vec
 en:e≠0
 gn:g≠0
 pp:prim p
 dd:prim d
 tf:t.R=e*p false
 tt:t.T=e*p true
 gf:t.U=g*d false
 gt:t.W=g*d true
 vt:t.V=0
 pe:e.natDegree+ht p≤352548
 dg:g.natDegree+ht d≤352548
 nz:det (V47.sq p) d≠0
 jet: ∀i j,f.H^3∣CM47 t i j+e*p j*(msg47 f i)^4+f.H*(g*d i)*(msg47 f j)^2
theorem Pack47.jet47 (t:Pack47 f False) (hq:q=1∨q=2) (hs:4≤ S.card):
  ∀ i j,f.H^3∣CM47 t i j+(if j then t.T else t.R)*(msg47 f i)^4+
   f.H*(if i then t.W else t.U)*(msg47 f j)^2:=by
 have v:=(t.high id).1
 have all (z:K) (_:z∈S):
   f.H^3∣cubic47 (zc47 q z)
    (t.c₀+t.R*f.Y0^4+f.H*t.U*f.Y0^2) (t.c₁+t.T*f.Y0^4+f.H*t.U*f.Y1^2)
    (t.c₂+t.R*f.Y1^4+f.H*t.W*f.Y0^2) (t.c₃+t.T*f.Y1^4+f.H*t.W*f.Y1^2):=by
  have e:=t.contact z
  rw[add_assoc,zc47,formCubic47,v] at e
  convert e using 1
  unfold cubic47 zc47
  ring
 obtain ⟨a,b,c,d⟩:=cubic47_dvd hq hs all
 rintro (_|_) (_|_)
 ·exact a
 ·exact b
 ·exact c
 ·exact d
theorem Pack47.duo (t:Pack47 f False) (hq:q=1∨q=2) (hs:4≤ S.card):
  Nonempty (Duo47 f):=by
 let r:Vec:=fun i=> if i then t.T else t.R
 let u:Vec:=fun i=> if i then t.W else t.U
 obtain ⟨vt,live⟩:=t.high id
 unfold rs47 at live
 rw[vt,mul_zero,sub_zero] at live
 have rn:r false≠0∨r true≠0:=by
  change t.R≠0∨t.T≠0
  by_contra! h
  simp[h.1,h.2] at live
 have un:u false≠0∨u true≠0:=by
  change t.U≠0∨t.W≠0
  by_contra! h
  simp[h.1,h.2] at live
 obtain ⟨e,p,en,ep,cp,pe⟩:=prim.reduced r rn
 obtain ⟨g,d,gn,gd,cd,dg⟩:=prim.reduced u un
 have ef:t.R=e*p false:=ep false
 have et:t.T=e*p true:=ep true
 have gf:t.U=g*d false:=gd false
 have gt:t.W=g*d true:=gd true
 refine ⟨t,e,g,p,d,en,gn,cp,cd,ef,et,gf,gt,vt,?_,?_,?_,?_⟩
 ·rw[pe]
  exact max_le t.rd t.td
 ·rw[dg]
  exact max_le t.ud t.wd
 ·intro no
  apply live
  rw[ef,et,gf,gt]
  unfold det V47.sq at no
  linear_combination e^2*g*no
 ·intro i j
  rw[←ep,←gd]
  exact t.jet47 hq hs i j
namespace Duo47
variable (a:Duo47 f)
noncomputable def M:Mat:=CM47 a.t
theorem cd (i j:Bool):(a.M i j).natDegree≤4546848:=by
 cases i<;>cases j
 ·exact a.t.c0d
 ·exact a.t.c1d
 ·exact a.t.c2d
 ·exact a.t.c3d
theorem cf (i j:Bool):(a.M i j).natDegree≤2449696+f.H.natDegree:=by
 cases i<;>cases j
 ·exact a.t.c0f
 ·exact a.t.c1f
 ·exact a.t.c2f
 ·exact a.t.c3f
theorem root_out (hs:100000000≤ S.card)
  (N:Vec) (T:K[X]) (tn:T≠0)
  (eq: ∀i j,T^4*a.M i j+a.e*a.p j*(N i)^4+f.H*(a.g*a.d i)*T^2*(N j)^2=0):
  False:=by
 have:=a.t.card
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< a.t.I₀.card)
 obtain ⟨g,ha,hb,hc⟩:=a.t.factor z hz
 have a0:=eq false false
 have b0:=eq false true
 have a1:=eq true false
 have b1:=eq true true
 change T^4*a.t.c₀+_+_=0 at a0
 change T^4*a.t.c₁+_+_=0 at b0
 change T^4*a.t.c₂+_+_=0 at a1
 change T^4*a.t.c₃+_+_=0 at b1
 let x:=C (z^q)
 apply f.noRoot z (a.t.sub hz) (N false+x*N true) T tn
 rw[ha,hb,hc,a.tf,a.tt,a.gf,a.gt,a.vt,
  show (N false+x*N true)^4=((N false+x*N true)^2)^2 by ring,
  add_pow_char _ _ 2,add_pow_char _ _ 2]
 change g*ax47 (x^2) _ _*_+f.H*(g*bx47 (x^2) _ _ _)*_*_+g*cubic47 (x^2) _ _ _ _*_=0
 unfold ax47 bx47 cubic47
 linear_combination g*a0+g*x^2*b0+g*x^4*a1+g*x^6*b1
end Duo47
end
namespace Duo47
variable (a:Duo47 f)
section
noncomputable def O:Vec:=fun i=> det a.p (a.M i)
noncomputable def B:K[X]:=det a.p (V47.sq (msg47 f))
theorem oh (i:Bool):f.H^3∣a.O i+f.H*a.g*a.d i*a.B:=by
 obtain ⟨l,h⟩:=a.jet i false
 obtain ⟨r,k⟩:=a.jet i true
 refine ⟨a.p true*l+a.p false*r,?_⟩
 unfold O B det V47.sq M
 linear_combination a.p true*h+a.p false*k -
  a.e*a.p false*a.p true*(msg47 f i)^4*CharTwo.two_eq_zero (R:=K[X])
theorem od:ht a.O≤ ht a.p+2449696+f.H.natDegree:=by
 apply le_ht
 intro i
 have h:=(det_deg a.p (a.M i)).trans (Nat.add_le_add_left (le_ht (a.cf i)) _)
 unfold O
 omega
theorem dz:det a.d a.O=0:=by
 have div:f.H^3∣det a.d a.O:=by
  obtain ⟨l,h⟩:=a.oh false
  obtain ⟨r,k⟩:=a.oh true
  refine ⟨a.d true*l+a.d false*r,?_⟩
  unfold det
  linear_combination a.d true*h+a.d false*k-
   a.d true*a.d false*f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
 by_contra n
 have he:=natDegree_le_of_dvd div n
 rw[natDegree_pow] at he
 have:=det_deg a.d a.O
 have:=f.hd
 have:=a.pe
 have:=a.dg
 have:=a.od
 omega
structure Link where
 L:K[X]
 err:K[X]
 rel: ∀ i,a.O i=f.H*a.d i*L
 low:L=a.g*a.B+f.H^2*err
 ld:L.natDegree+ht a.d≤2449696+ht a.p
theorem link:Nonempty a.Link:=by
 obtain ⟨r,rr⟩:=a.dd.factor a.dz
 have d:f.H^3∣r+f.H*a.g*a.B:=by
  apply a.dd.remove
  intro i
  convert a.oh i using 1
  rw[rr];ring
 obtain ⟨s,hs⟩:=d
 let L:=a.g*a.B+f.H^2*s
 have rl:r=f.H*L:=by
  unfold L
  linear_combination hs-f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
 have rel (i:Bool):a.O i=f.H*a.d i*L:=by rw[rr,rl];ring
 refine ⟨L,s,rel,rfl,?_⟩
 by_cases zero:L=0
 ·rw[zero,natDegree_zero]
  have:=a.dg
  omega
 obtain ⟨i,ni,n⟩:=a.dd.live
 have u:=(at_le a.O i).trans a.od
 rw[rel,natDegree_mul (mul_ne_zero f.hn ni) zero,natDegree_mul f.hn ni,n] at u
 omega
end
section
theorem flat_of (h:(a.p false*a.p true).derivative=0):
  ∀i,(a.p i).derivative=0:=by
 have d:det a.p (fun i=> (a.p i).derivative)=0:=by
  unfold det
  rw[derivative_mul,mul_comm (a.p false).derivative] at h
  exact h
 obtain ⟨r,rr⟩:=a.pp.factor d
 intro i
 have v:a.p i∣(a.p i).derivative:=⟨r,rr i⟩
 by_cases z:(a.p i).natDegree=0
 ·exact derivative_of_natDegree_zero z
 exact by_contra (fun ne=> (natDegree_derivative_lt z).not_ge (natDegree_le_of_dvd v ne))
theorem denom_add {F:Type*} [Field F] [CharP F 2] {h p e:F[X]} (en:e≠0) (hn:h≠0) (pn:p≠0)
  (dp:p.derivative=0):
  (denominator (h*e*p)).natDegree+p.natDegree≤(h*e*p).natDegree ∧
  (denominator (h*e*p)).natDegree≤ h.natDegree+(denominator e).natDegree:=by
 let G (x:F[X]):=EuclideanDomain.gcd x x.derivative
 have ng {x:F[X]} (n:x≠0):G x≠0:=by
  intro z
  have d:G x∣x:=EuclideanDomain.gcd_dvd_left ..
  exact n (by simpa [z] using d)
 have f {x:F[X]} (n:x≠0):
   (G x).natDegree+(denominator x).natDegree=x.natDegree:=by
  let g:=EuclideanDomain.gcd x x.derivative
  have ga:g∣x:=EuclideanDomain.gcd_dvd_left _ _
  have gn:g≠0:=fun z=> n (by simpa [z] using ga)
  have fact:g*denominator x=x:=EuclideanDomain.mul_div_cancel' gn ga
  change g.natDegree+_=_
  rw[←natDegree_mul gn (denominator_nonzero_and_relation x n).1,fact]
 have dvd:G e*p∣G (h*e*p):=by
  apply EuclideanDomain.dvd_gcd
  ·exact mul_dvd_mul (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h) (dvd_refl _)
  rw[derivative_mul,dp,mul_zero,add_zero,derivative_mul]
  exact mul_dvd_mul (dvd_add
   (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h.derivative)
   (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right e e.derivative) h)) (dvd_refl _)
 have ne:=mul_ne_zero (mul_ne_zero hn en) pn
 have g:=natDegree_le_of_dvd dvd (ng ne)
 rw[natDegree_mul (ng en) pn] at g
 have h1:=f ne
 have h2:=f en
 rw[natDegree_mul (mul_ne_zero hn en) pn,natDegree_mul hn en] at h1 ⊢
 omega
theorem factored (z:K) (hz:z∈a.t.I₀):
  ∃ h:K[X],f.a z=h*a.e*atx a.p (zc47 q z) ∧
  f.b z=h*a.g*atx a.d ((zc47 q z)^2) ∧
  f.c z=h*cubic47 (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃:=by
 obtain ⟨h,ha,hb,hc⟩:=a.t.factor z hz
 refine ⟨h,?_,?_,hc⟩
 ·rw[ha,a.tf,a.tt];unfold ax47 atx;ring
 ·rw[hb,a.gf,a.gt,a.vt];unfold bx47 atx;ring
theorem linearDeg (p:Vec) {n:ℕ} (hq:q=1∨q=2) {J:Finset K}
  (hs:4≤ J.card) (h: ∀z∈J,(atx p (zc47 q z)).natDegree≤ n):
  ht p≤ n:=by
 have c (z:K) (hz:z∈J):
   (cubic47 (zc47 q z) (p false) (p true) 0 0).natDegree≤ n:=by
  simpa [cubic47,atx] using h z hz
 obtain ⟨d,e,_⟩:=cubic47_deg hq hs c
 exact max_le d e
theorem psmall (flat: ∀i,(a.p i).derivative=0) (wide:f.Wider)
  (hq:q=1∨q=2) (hs:100000000≤ S.card)
  {k den ℓ:ℕ} (ad0:∀ z∈S,(f.a z).natDegree+ℓ≤k)
  (wd0:∀ z∈S,den≤(denominator (f.a z)).natDegree) (pick:4*k+ℓ≤1057644+den):
  ht a.p≤107168:=by
 have:=a.t.card
 apply linearDeg _ hq (by omega:4≤ a.t.I₀.card)
 intro z hz
 obtain ⟨h,ha,_⟩:=a.factored z hz
 have an:=f.an z (a.t.sub hz)
 have ad:=ad0 z (a.t.sub hz)
 have wd:=wd0 z (a.t.sub hz)
 have lb:=wide z (a.t.sub hz)
 rw[ha] at an ad lb wd
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (zc47_deg q z),flat,flat]
  ring
 have:=(denom_add a.en (left_ne_zero_of_mul (left_ne_zero_of_mul an))
   (right_ne_zero_of_mul an) dp).1
 omega
end
end Duo47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
noncomputable def core47 {F:Type*} [Field F] (a:F[X]):=EuclideanDomain.gcd a a.derivative
theorem deggcd47 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
  (denominator a).natDegree+(core47 a).natDegree=a.natDegree:=by
 have gd:core47 a∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 have g:core47 a≠0:=by intro h; rw[h] at gd;exact an (zero_dvd_iff.mp gd)
 have dn:=(denominator_nonzero_and_relation _ an).1
 have eq:core47 a*denominator a=a:=EuclideanDomain.mul_div_cancel' g gd
 rw[←natDegree_mul dn g,mul_comm,eq]
include f in
theorem guard47 (unpaid:¬ FourthRow47 D) :
  198621≤(denominator (D.gj 2)).natDegree ∧
  (core47 (D.gj 2)).natDegree≤63480∧f.E.natDegree≤101092 ∧
  (loc (low D)).natDegree≤88352∧D.n3≤33698∧cost D≤352548∧198621≤ cost D ∧
  (core47 (D.gj 2)).natDegree+2*f.E.natDegree≤210241 ∧
  2*(core47 (D.gj 2)).natDegree+f.E.natDegree+4*(loc (low D)).natDegree≤353408:=by
 have g:=deggcd47 _ D.g2_ne_zero
 have a:=(degABC D).1
 have sh:=f.cap.short
 have sh63:=f.width63
 have ec:=f.cap.high
 have sx:=f.cap.syz
 have sl:=f.slack
 have ev63:=f.even60
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
  have low:=D.hWF_lo
  change 5242875≤ D.W_F+1 at low
  change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
  omega
 unfold FourthRow47 at unpaid
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
include f in
theorem guard50 (unpaid:¬ FourthRow47 D) (u:ℕ)
  (u3:3*u≤(core47 (D.gj 2)).natDegree+f.E.natDegree)
  (u4:4*u≤(core47 (D.gj 2)).natDegree+2*f.E.natDegree) :
  u≤42320∧28*u+2*f.E.natDegree ≤1311908:=by
 have g:=deggcd47 _ D.g2_ne_zero
 have a:=(degABC D).1
 have sh:=f.cap.short
 have sh63:=f.width63
 have ec:=f.cap.high
 have sx:=f.cap.syz
 have sl:=f.slack
 have ev63:=f.even60
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
  have low:=D.hWF_lo
  change 5242875≤ D.W_F+1 at low
  change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
  omega
 unfold FourthRow47 at unpaid
 constructor<;>lia
include f in
theorem weight50 :
  cost D+2*(loc (low D)).natDegree+f.E.natDegree≤453640 ∧
  2*cost D+3*(loc (low D)).natDegree≤705096 ∧
  cost D+(loc (low D)).natDegree≤352548:=by
 have sh:=f.cap.short
 have sh63:=f.width63
 have ec:=f.cap.high
 have sx:=f.cap.syz
 have h:=f.cap.raw
 constructor
 ·omega
 constructor<;>omega
end Twin
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Family47
variable {S:Finset K} {q:ℕ}
structure Bands (f:Family47 S q) (cap den mid:ℕ) where
 r:f.Rich
 ad:∀z∈S,(f.a z).natDegree+r.l.natDegree≤ cap
 bd:∀z∈S,(f.b z).natDegree≤ cap
 cd:∀z∈S,(f.c z).natDegree+r.l.natDegree≤4194300+cap
 wd:∀z∈S,den≤(denominator (f.a z)).natDegree
 md:∀z∈S,mid≤(f.b z).natDegree
 ld:cap=352548 → r.l.natDegree≤78697
end Family47
end
section
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)
section
theorem ht_point (p:Vec) {J:Finset K} (hq:q=1∨q=2) (hs:4≤ J.card)
  (b:Bool):∃z∈J,ht p≤(atx p (if b then (zc47 q z)^2 else zc47 q z)).natDegree:=by
 by_contra! e
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< J.card)
 have:=e z hz
 have maxd:ht p≤ht p-1:=by
  cases b
  ·exact linearDeg p hq hs fun z hz => by have y:=e z hz;simp at y;omega
  have d (z:K) (hz:z∈J) :
   (cubic47 (zc47 q z) (p false) 0 (p true) 0).natDegree≤ht p-1:=by
   have l:(atx p (zc47 q z ^ 2)).natDegree<ht p:=e z hz
   simpa [cubic47,atx] using (show (atx p (zc47 q z ^ 2)).natDegree≤ht p-1 by omega)
  obtain ⟨u,_,v,_⟩:=cubic47_deg hq hs d
  exact max_le u v
 omega
variable {k den mid:ℕ} (p:f.Bands k den mid)
theorem c_price (hq:q=1∨q=2) (hs:100000000≤ S.card) :
  ∀ i j,(a.M i j).natDegree≤4194300+k-p.r.l.natDegree:=by
 have:=a.t.card
 have c (z:K) (hz:z∈a.t.I₀) :
   (cubic47 (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃).natDegree≤4194300+k-p.r.l.natDegree:=by
  obtain ⟨u,ha,_,hc⟩:=a.factored z hz
  have cd:=p.cd z (a.t.sub hz)
  have an:=f.an z (a.t.sub hz)
  rw[ha] at an
  rw[hc] at cd
  by_cases zero:cubic47 (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃=0
  ·rw[zero,natDegree_zero];omega
  rw[natDegree_mul (left_ne_zero_of_mul (left_ne_zero_of_mul an)) zero] at cd
  omega
 obtain ⟨d,v,y,z⟩:=cubic47_deg hq (by omega:4≤ a.t.I₀.card) c
 rintro (_|_) (_|_)
 ·exact d
 ·exact v
 ·exact y
 ·exact z
end
section
variable {k den mid:ℕ} (p:f.Bands k den mid)
theorem den_le:(denominator a.e).natDegree≤a.e.natDegree:=by
 simpa using (denom_add a.en (one_ne_zero:(1:K[X])≠0)
  (one_ne_zero:(1:K[X])≠0) derivative_one).1
theorem atx_deg (r:Vec) {x:K[X]} (deg:x.natDegree=0) :
  (atx r x).natDegree≤ ht r:=by
 apply (natDegree_add_le _ _).trans
 apply max_le (at_le _ _)
 apply natDegree_mul_le.trans
 rw[deg,zero_add];exact at_le _ _
theorem pp_cost (flat:∀i,(a.p i).derivative=0)
  (hq:q=1∨q=2) (hs:100000000≤ S.card) :
  a.e.natDegree+ht a.p+p.r.l.natDegree≤ k∧den+ht a.p+p.r.l.natDegree≤ k ∧
  den+a.e.natDegree+ht a.p+p.r.l.natDegree≤ k+(denominator a.e).natDegree ∧
  mid+a.e.natDegree+ht a.p+p.r.l.natDegree≤ k+a.g.natDegree+ht a.d:=by
 have:=a.t.card
 obtain ⟨z,hz,hp⟩:=ht_point a.p hq (by omega:4≤ a.t.I₀.card) false
 change ht a.p≤(atx a.p (zc47 q z)).natDegree at hp
 obtain ⟨h,ha,hb,_⟩:=a.factored z hz
 have an:=f.an z (a.t.sub hz)
 have ad:=p.ad z (a.t.sub hz)
 have wd:=p.wd z (a.t.sub hz)
 have md:=p.md z (a.t.sub hz)
 rw[ha] at an ad wd
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (zc47_deg q z),flat,flat]
  ring
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul an)
 have pn:=right_ne_zero_of_mul an
 obtain ⟨m,r⟩:=denom_add a.en hn pn dp
 rw[natDegree_mul (mul_ne_zero hn a.en) pn,natDegree_mul hn a.en] at ad m
 rw[hb] at md
 have dd:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,zc47_deg])
 have ub:=md.trans natDegree_mul_le
 rw[natDegree_mul hn a.gn] at ub
 omega
include p in
theorem dd_cost (flat:∀i,(a.p i).derivative=0)
  (hq:q=1∨q=2) (hs:100000000≤ S.card) (nz:∀z∈S,f.b z≠0) :
  a.g.natDegree+ht a.d≤ k∧den+a.g.natDegree+ht a.d≤ k+(denominator a.e).natDegree:=by
 have:=a.t.card
 obtain ⟨z,hz,hp⟩:=ht_point a.d hq (by omega:4≤ a.t.I₀.card) true
 change ht a.d≤(atx a.d ((zc47 q z)^2)).natDegree at hp
 obtain ⟨h,ha,hb,_⟩:=a.factored z hz
 have an:=f.an z (a.t.sub hz)
 have bd:=p.bd z (a.t.sub hz)
 have wd:=p.wd z (a.t.sub hz)
 have md:=p.md z (a.t.sub hz)
 have bn:f.b z≠0:=nz z (a.t.sub hz)
 rw[ha] at an wd
 rw[hb] at bn bd
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (zc47_deg q z),flat,flat]
  ring
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul an)
 have pn:=right_ne_zero_of_mul an
 have:=(denom_add a.en hn pn dp).2
 rw[natDegree_mul (mul_ne_zero hn a.gn) (right_ne_zero_of_mul bn),natDegree_mul hn a.gn] at bd
 omega
end
end Duo47
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitPackOfFourthVAB47
end Batch68PackOfFourthVAB47

section Batch68GroupOfFourthShiftRatio47
set_option linter.all false

section UnitGroupOfFourthVDeg47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)
section
noncomputable def χ:K[X]:=det (V47.sq a.p) a.d
noncomputable def Δ:K[X]:=a.g^3*a.χ
noncomputable def T:K[X]:=a.g^2*a.χ
noncomputable def F:Vec:=fun j => det (V47.sq a.p) (col a.M j)
theorem χn:a.χ≠0:=a.nz
theorem tn:a.T≠0:=mul_ne_zero (pow_ne_zero _ a.gn) a.χn
theorem χd:a.χ.natDegree≤2*ht a.p+ht a.d:=by
 have d:=det_deg (V47.sq a.p) a.d
 rw[ht_sq] at d
 exact d
theorem xjet (j:Bool) :
  ∃ r:K[X],a.F j=a.e*a.p j*a.B^2+f.H*a.g*a.χ*(msg47 f j)^2+f.H^3*r:=by
 obtain ⟨l,h⟩:=a.jet false j
 obtain ⟨r,k⟩:=a.jet true j
 refine ⟨a.p true^2*l+a.p false^2*r,?_⟩
 unfold F B χ det col V47.sq M
 rw[add_pow_char _ _ 2]
 linear_combination a.p true^2*h+a.p false^2*k -
  (a.p true^2*(a.e*a.p j*(msg47 f false)^4+f.H*(a.g*a.d false)*(msg47 f j)^2)
  +a.p false^2*(a.e*a.p j*(msg47 f true)^4+f.H*(a.g*a.d true)*(msg47 f j)^2))*CharTwo.two_eq_zero (R:=K[X])
structure Project (l:a.Link) where
 A:Vec
 zz:Vec
 high:∀j,f.H*A j=a.g^2*a.F j+a.e*a.p j*l.L^2
 low:∀j,A j=a.Δ*(msg47 f j)^2+f.H^2*zz j
 z:∀j,∃ v:K[X],zz j=a.g^2*v+f.H*a.e*a.p j*l.err^2
namespace Link
variable {a} (l:a.Link)
theorem project:Nonempty (a.Project l):=by
 choose v hv using a.xjet
 let zz:Vec:=fun j => a.g^2*v j+f.H*a.e*a.p j*l.err^2
 let A:Vec:=fun j => a.Δ*(msg47 f j)^2+f.H^2*zz j
 refine ⟨A,zz,?_,fun _ => rfl,fun j => ⟨v j,rfl⟩⟩
 intro j
 unfold A zz Δ
 rw[hv j,l.low,add_pow_char _ _ 2]
 linear_combination -a.g^2*a.e*a.p j*a.B^2*CharTwo.two_eq_zero (R:=K[X])
end Link
end
namespace Project
variable {a} {l:a.Link} (b:a.Project l)
section
theorem crossed:det a.p b.A=a.T*l.L:=by
 apply mul_left_cancel₀ f.hn
 have x:=b.high false
 have y:=b.high true
 have h:=l.rel false
 have k:=l.rel true
 unfold F col det V47.sq at x y
 unfold O det at h k
 unfold det T χ det V47.sq
 linear_combination a.p true*x+a.p false*y+a.g^2*a.p true^2*h+a.g^2*a.p false^2*k
  + a.e*a.p false*a.p true*l.L^2*CharTwo.two_eq_zero (R:=K[X])
noncomputable def err:Mat:=fun i j =>
  a.Δ^2*a.M i j+a.e*a.p j*(b.A i)^2+f.H*a.g*a.d i*a.Δ*b.A j
theorem row_zero (i:Bool):det a.p (b.err i)=0:=by
 have h:=l.rel i
 have k:=b.crossed
 unfold det T at k
 unfold O det at h
 unfold det err Δ
 linear_combination (a.g^3*a.χ)^2*h+f.H*a.g*a.d i*(a.g^3*a.χ)*k +
  (a.p true*a.e*a.p false*b.A i^2+f.H*a.d i*l.L*(a.g^3*a.χ)^2)*CharTwo.two_eq_zero (R:=K[X])
theorem col_zero (j:Bool):det (V47.sq a.p) (col b.err j)=0:=by
 have s:=congrArg (fun x:K[X] => x^2) b.crossed
 have h:=b.high j
 unfold det T at s
 rw[add_pow_char _ _ 2] at s
 unfold F det V47.sq col at h
 change _=_
 unfold det V47.sq col err Δ
 have t:a.p true^2*a.d false+a.p false^2*a.d true=a.χ:=rfl
 linear_combination-(a.g^2*a.χ)^2*h+a.e*a.p j*s+ f.H*a.g^4*a.χ*b.A j*t+
  f.H*(a.g^2*a.χ)^2*b.A j*CharTwo.two_eq_zero (R:=K[X])
theorem extend (i j:Bool) :
  ∃v:K[X],b.err i j=f.H^3*(a.Δ^2*v+f.H*a.e*a.p j*(b.zz i)^2+a.g*a.d i*a.Δ*b.zz j):=by
 obtain ⟨v,h⟩:=a.jet i j
 refine ⟨v,?_⟩
 unfold err M
 rw[b.low,b.low,add_pow_char _ _ 2]
 linear_combination a.Δ^2*h
end
section
theorem weave:∃ w:K[X],∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w:=by
 have single (i:Bool):∃r:K[X],∀j,b.err i j=f.H^3*a.p j*r:=by
  obtain ⟨k,hk⟩:=a.pp.factor (b.row_zero i)
  have div:f.H^3∣k:=by
   apply a.pp.remove
   intro j
   rw[←hk]
   obtain ⟨z,r⟩:=b.extend i j
   rw[r]
   exact dvd_mul_right _ _
  obtain ⟨r,hr⟩:=div
  exact ⟨r,fun j => by rw[hk,hr];ring⟩
 choose v h using single
 obtain ⟨j,hj,_⟩:=a.pp.live
 have con:det (V47.sq a.p) v=0:=by
  have r:=b.col_zero j
  unfold det col at r
  rw[h,h] at r
  unfold det
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 f.hn) hj)
  linear_combination r
 obtain ⟨w,hw⟩:=a.pp.squared.factor con
 refine ⟨w,fun i j => ?_⟩
 rw[h,hw];unfold V47.sq;ring
theorem entry {w:K[X]} (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (i j:Bool) :
  ∃v:K[X],a.p j*(a.p i)^2*w=a.Δ^2*v+f.H*a.e*a.p j*(b.zz i)^2+a.g*a.d i*a.Δ*b.zz j:=by
 obtain ⟨v,h⟩:=b.extend i j
 refine ⟨v,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero 3 f.hn)
 rw[←h,e];ring
theorem nonzero (hs:100000000≤ S.card) {w:K[X]} (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s:∀i,∃n:K[X],a.g*a.χ*b.A i=n^2):w≠0:=by
 intro z
 choose n hn using s
 apply a.root_out hs n a.T a.tn
 intro i j
 rw[show (n i)^4=((n i)^2)^2 by ring,← hn,← hn]
 have h:=e i j
 rw[z,mul_zero] at h
 unfold err Δ at h
 unfold T
 linear_combination (a.g*a.χ)^2*h
end
section
theorem costL {c:ℕ} (cc:∀ i j,(a.M i j).natDegree ≤ c) :
  l.L.natDegree+f.H.natDegree+ht a.d≤ c+ht a.p∨l.L.natDegree=0:=by
 by_cases n:l.L=0
 ·exact Or.inr (by rw[n,natDegree_zero])
 obtain ⟨i,ni,hi⟩:=a.dd.live
 have u:(a.O i).natDegree≤ ht a.p+c :=
  (det_deg _ _).trans (Nat.add_le_add_left (le_ht (cc i)) _)
 rw[l.rel,natDegree_mul (mul_ne_zero f.hn ni) n,natDegree_mul f.hn ni,hi] at u
 left;omega
theorem costA {c:ℕ} (cc:∀ i j,(a.M i j).natDegree ≤ c) :
  ht b.A+f.H.natDegree≤ max (2*a.g.natDegree+2*ht a.p+c)
   (a.e.natDegree+ht a.p+2*l.L.natDegree)∨ht b.A=0:=by
 obtain ⟨j,hj⟩:=ach b.A
 by_cases n:b.A j=0
 ·exact Or.inr (by rw[←hj,n,natDegree_zero])
 left
 rw[←hj,add_comm,←natDegree_mul f.hn n,b.high]
 apply (natDegree_add_le _ _).trans
 apply max_le_max
 ·have u:=det_deg (V47.sq a.p) (col a.M j)
  rw[ht_sq] at u
  have hc:ht (col a.M j)≤ c:=le_ht (fun i => cc i j)
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
  unfold F
  omega
 ·apply natDegree_mul_le.trans
  rw[natDegree_pow]
  exact Nat.add_le_add_right (natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)) _
theorem costW {c:ℕ} (cc:∀ i j,(a.M i j).natDegree ≤ c)
  {w:K[X]} (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (wn:w≠0) :
  w.natDegree+3*f.H.natDegree+3*ht a.p ≤
  max (max (6*a.g.natDegree+2*a.χ.natDegree+c) (a.e.natDegree+ht a.p+2*ht b.A))
   (f.H.natDegree+4*a.g.natDegree+ht a.d+a.χ.natDegree+ht b.A):=by
 obtain ⟨i,ni,hi⟩:=a.pp.live
 have x:w.natDegree+3*f.H.natDegree+3*ht a.p=(b.err i i).natDegree:=by
  have nf:=pow_ne_zero 3 f.hn
  have np:=mul_ne_zero nf ni
  rw[e,natDegree_mul (mul_ne_zero np (pow_ne_zero 2 ni)) wn,natDegree_mul np
   (pow_ne_zero _ ni),natDegree_mul nf ni,natDegree_pow,natDegree_pow,hi]
  omega
 have h:a.Δ.natDegree≤3*a.g.natDegree+a.χ.natDegree:=by
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
 rw[x,err]
 apply (natDegree_add_le _ _).trans
 apply max_le_max
 ·apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   have:=cc i i
   omega
  ·apply natDegree_mul_le.trans
   rw[natDegree_pow]
   have u:=natDegree_mul_le (p:=a.e) (q:=a.p i)
   have:=at_le b.A i
   omega
 ·have u:=(natDegree_mul_le (p:=f.H*a.g*a.d i*a.Δ) (q:=b.A i))
  have v:=natDegree_mul_le (p:=f.H*a.g*a.d i) (q:=a.Δ)
  have t:=natDegree_mul_le (p:=f.H*a.g) (q:=a.d i)
  have r:=natDegree_mul_le (p:=f.H) (q:=a.g)
  have:=at_le b.A i
  have:=at_le a.d i
  omega
end
section
theorem sqA (sm:ht a.p≤107168)
  (joint:a.e.natDegree+5*ht a.p+5237777≤3*f.H.natDegree) (i:Bool) :
  ∃n:K[X],a.g*a.χ*b.A i=n^2:=by
 apply (derivative_eq_zero_iff_sq _).mp
 have dv:f.H^2∣(a.g*a.χ*b.A i).derivative:=by
  have e:a.g*a.χ*b.A i=(a.T*msg47 f i)^2+f.H^2*(a.g*a.χ*b.zz i):=by
   rw[b.low];unfold T Δ;ring
  rw[e,derivative_add,derivative_square,zero_add,derivative_mul,derivative_square,
   zero_mul,zero_add]
  exact dvd_mul_right _ _
 by_contra n
 have e:=natDegree_le_of_dvd dv n
 have v:=natDegree_derivative_le (a.g*a.χ*b.A i)
 have g:=natDegree_mul_le (p:=a.g*a.χ) (q:=b.A i)
 have m:=natDegree_mul_le (p:=a.g) (q:=a.χ)
 rw[natDegree_pow] at e
 have:=a.χd
 have:=a.dg
 have:=a.pe
 have:=at_le b.A i
 have:=b.costA a.cf
 have:=l.ld
 have:=f.hd
 lia
end
section
private theorem remove_fourth {p:Vec} (cp:prim p)
  (fl:∀i,(p i).derivative=0) (R U:K[X])
  (dv:∀i,∃m:K[X],R∣(p i)^2*U+m^4) :
  ∃y:K[X],R∣U+y^4:=by
 obtain ⟨s,t,e⟩:=cp
 obtain ⟨x,hx⟩:=(derivative_eq_zero_iff_sq _).mp (fl false)
 obtain ⟨z,hz⟩:=(derivative_eq_zero_iff_sq _).mp (fl true)
 obtain ⟨m,dm⟩:=dv false
 obtain ⟨n,dn⟩:=dv true
 have ep:(s*x)^4*(p false)^2+(t*z)^4*(p true)^2=1:=by
  have e4:=congrArg (fun v:K[X] => v^4) e
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,one_pow,hx,hz] at e4
  rw[hx,hz]
  linear_combination e4
 refine ⟨s*x*m+t*z*n,?_⟩
 have k:=dvd_add (dvd_mul_of_dvd_right dm ((s*x)^4)) (dvd_mul_of_dvd_right dn ((t*z)^4))
 convert k using 1
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 linear_combination -U*ep
theorem fourth_div (fl:∀ i,(a.p i).derivative=0)
  {w:K[X]} (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s:∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (u:K[X]) (hl:f.H*u=Ndom) :
  ∃y:K[X],a.g^6*a.e^3*u^4*a.χ^3*f.H^3∣Ndom^3*((a.g*a.χ)^2*a.e^3*u*w)+y^4:=by
 apply remove_fourth a.pp fl
 intro i
 have sqz:(a.g*a.χ*b.zz i).derivative=0:=by
  obtain ⟨n,qn⟩:=s i
  rw[b.low,mul_add,show a.g*a.χ*(a.Δ*msg47 f i^2)=(a.T*msg47 f i)^2 by unfold Δ T;ring,
   show a.g*a.χ*(f.H^2*b.zz i)=f.H^2*(a.g*a.χ*b.zz i) by ring] at qn
  have m:=congrArg derivative qn
  rw[derivative_add,derivative_square,derivative_mul,derivative_square,derivative_square,zero_mul,
    zero_add,zero_add] at m
  exact (mul_eq_zero.mp m).resolve_left (pow_ne_zero 2 f.hn)
 obtain ⟨n,dn⟩:=(derivative_eq_zero_iff_sq _).mp sqz
 refine ⟨f.H*a.e*u*n,?_⟩
 apply a.pp.remove
 intro j
 obtain ⟨v,t⟩:=b.entry e i j
 unfold Δ at t
 refine ⟨a.g^2*a.χ*v+a.d i*b.zz j,?_⟩
 rw[←hl,show (f.H*a.e*u*n)^4=(f.H*a.e*u)^4*(n^2)^2 by ring,←dn]
 linear_combination (a.g*a.χ)^2*a.e^3*u^4*f.H^3*t+
  a.p j*(f.H*a.e*u)^4*(a.g*a.χ*b.zz i)^2*CharTwo.two_eq_zero (R:=K[X])
end
end Project
end Duo47
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)
private theorem alive (x:L₀) :
  ∃i,a.p i≠0∧v4 ι₀ x (a.p i)=0:=by
 have some:∃i,((a.p i).map ι₀).eval x≠0:=by
  by_contra! h
  obtain ⟨u,v,e⟩:=a.pp
  have d:=congrArg (fun t:K[X] => (t.map ι₀).eval x) e
  simp[h] at d
 obtain ⟨i,h⟩:=some
 refine ⟨i,?_,vunit ι₀ x h⟩
 intro hi
 simp[hi] at h
namespace Project
variable {a} {l:a.Link} (b:a.Project l) {w:K[X]}
private theorem paid_entry (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0) (x:L₀) (m:ℤ) (sm:m≤1)
  (gg:At4 ι₀ x a.g 1) (hh:At4 ι₀ x f.H m) (zz:∀i,At4 ι₀ x (b.zz i) 1) :
  m+2≤v4 ι₀ x w:=by
 obtain ⟨i,pn,pu⟩:=a.alive x
 obtain ⟨v,hv⟩:=b.entry e i i
 have d:At4 ι₀ x a.Δ 3 :=
  ((gg.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) (m+2):=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact (((hh.mul (a40 ι₀ x a.e)).mul (a40 ι₀ x (a.p i))).mul
    ((zz i).pow 2)).weaken (by omega)
  ·exact (((gg.mul (a40 ι₀ x (a.d i))).mul d).mul (zz i)).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simpa using o
theorem shared (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0) (x:L₀) (gg:0< rootMultiplicity x (a.g.map ι₀))
  (hh:0< rootMultiplicity x (f.H.map ι₀)) :
  3≤ rootMultiplicity x (w.map ι₀):=by
 have g:At4 ι₀ x a.g 1:=by intro nz;unfold v4 mult;omega
 have h:At4 ι₀ x f.H 1:=by intro nz;unfold v4 mult;omega
 have z (i:Bool):At4 ι₀ x (b.zz i) 1:=by
  obtain ⟨v,hv⟩:=b.z i
  rw[hv]
  refine At4.add ?_ ?_
  ·exact ((g.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact (((h.mul (a40 ι₀ x a.e)).mul (a40 ι₀ x (a.p i))).mul
    (a40 ι₀ x (l.err^2))).weaken (by omega)
 have pay:=b.paid_entry e wn x 1 (by decide) g h z
 unfold v4 mult at pay
 omega
theorem sharedC (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (wn:w≠0) (x:L₀) (gg:0< rootMultiplicity x (a.χ.map ι₀))
  (hh:0< rootMultiplicity x (f.H.map ι₀)∨0< rootMultiplicity x (a.e.map ι₀)) :
  1≤ rootMultiplicity x (w.map ι₀):=by
 obtain ⟨i,pn,pu⟩:=a.alive x
 obtain ⟨v,hv⟩:=b.entry e i i
 have g:At4 ι₀ x a.χ 1:=by intro nz;unfold v4 mult;omega
 have h:At4 ι₀ x (f.H*a.e) 1:=by
  intro nz
  rw[vmul ι₀ x f.hn a.en]
  unfold v4 mult
  omega
 have d:At4 ι₀ x a.Δ 1:=((a40 ι₀ x (a.g^3)).mul g).weaken (by omega)
 have pay:At4 ι₀ x (a.p i*(a.p i)^2*w) 1:=by
  rw[hv]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((d.pow 2).mul (a40 ι₀ x v)).weaken (by omega)
  ·exact ((h.mul (a40 ι₀ x (a.p i))).mul (a40 ι₀ x ((b.zz i)^2))).weaken (by omega)
  ·exact (((a40 ι₀ x (a.g*a.d i)).mul d).mul (a40 ι₀ x (b.zz i))).weaken (by omega)
 have o:=pay (mul_ne_zero (mul_ne_zero pn (pow_ne_zero _ pn)) wn)
 rw[vmul ι₀ x (mul_ne_zero pn (pow_ne_zero _ pn)) wn,
  vmul ι₀ x pn (pow_ne_zero _ pn),vpow ι₀ x pn,pu] at o
 simp only[zero_mul,add_zero,zero_add,mul_zero] at o
 unfold v4 mult at o
 omega
theorem odd (e:∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s:∀i,∃n:K[X],a.g*a.χ*b.A i=n^2) (wn:w≠0)
  (x:L₀) (gg:rootMultiplicity x (a.g.map ι₀)%2=1)
  (cc:rootMultiplicity x (a.χ.map ι₀)=0) :
  2≤ rootMultiplicity x (w.map ι₀):=by
 by_cases hh:0< rootMultiplicity x (f.H.map ι₀)
 ·exact le_trans (by decide:2≤3) (b.shared e wn x (by omega) hh)
 have g:At4 ι₀ x a.g 1:=by intro nz;unfold v4 mult;omega
 have d:At4 ι₀ x a.Δ 3 :=
  ((g.pow 3).mul (a40 ι₀ x a.χ)).weaken (by norm_num)
 have hv:v4 ι₀ x f.H=0:=by unfold v4 mult;omega
 have z (i:Bool):At4 ι₀ x (b.zz i) 1:=by
  have aa:At4 ι₀ x (b.A i) 1:=by
   intro an
   obtain ⟨n,en⟩:=s i
   have nn:n≠0:=by
    intro h
    exact (mul_ne_zero (mul_ne_zero a.gn a.χn) an) (en.trans (by simp[h]))
   have va:=congrArg (v4 ι₀ x) en
   rw[vmul ι₀ x (mul_ne_zero a.gn a.χn) an,vmul ι₀ x a.gn a.χn,vpow ι₀ x nn] at va
   unfold v4 mult at va ⊢
   omega
  have bzz:At4 ι₀ x (f.H^2*b.zz i) 1:=by
   have showz:f.H^2*b.zz i=b.A i+a.Δ*(msg47 f i)^2:=by
    rw[b.low]
    linear_combination -(a.Δ*(msg47 f i)^2)*CharTwo.two_eq_zero (R:=K[X])
   rw[showz]
   exact aa.add ((d.mul (a40 ι₀ x ((msg47 f i)^2))).weaken (by omega))
  intro zn
  have order:=bzz (mul_ne_zero (pow_ne_zero 2 f.hn) zn)
  rw[vmul ι₀ x (pow_ne_zero _ f.hn) zn,vpow ι₀ x f.hn,hv] at order
  simpa using order
 have pay:=b.paid_entry e wn x 0 (by decide) g (a40 ι₀ x f.H) z
 unfold v4 mult at pay
 omega
end Project
end Duo47
end Family47
end
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
theorem cubic_delta (κ M P:K[X]) (mh:hasseDeriv 2 M=κ*M.derivative) :
  M*L κ (M^3*P)+M.derivative*(M^3*P).derivative=M^4*L κ P:=by
 rw[show M^3=M^2*M by ring]
 unfold L
 simp only[hasse2_mul,hasse2_square,mh,derivative_mul,derivative_square,zero_mul,zero_add]
 linear_combination (M^2*M.derivative^2*P+M^3*M.derivative*P.derivative +
   κ*M^3*M.derivative*P)*CharTwo.two_eq_zero (R:=K[X])
theorem cubic_flat (κ M P t V e n:K[X]) (mh:hasseDeriv 2 M=κ*M.derivative)
  (h:M^3*P=n^4+t^2*e^4*V) :
  M^4*L κ P=M*L κ (t^2*e^4*V)+M.derivative*(t^2*e^4*V).derivative:=by
 rw[←cubic_delta κ M P mh,h,L,map_add,hasse2_fourth,derivative_add,derivative_fourth,
   zero_add,zero_add]
 rfl
theorem delta_row (κ M e h t v:K[X]) (mh:hasseDeriv 2 M=κ*M.derivative) :
  L κ (M*h^4+t^2*(e*v))=t.derivative^2*e*v+t^2*L κ (e*v):=by
 unfold L
 simp only[map_add,hasse2_mul,hasse2_square,hasse2_fourth,mh,derivative_mul,
  derivative_fourth,derivative_square,mul_zero,zero_mul,add_zero,zero_add]
 linear_combination κ*M.derivative*h^4*CharTwo.two_eq_zero (R:=K[X])
end Span47
end
end Family47
section
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Rank3
section
variable {F:Type*} [Field F] [CharP F 2]
theorem L_four (κ P Q:F[X]):L κ (P^4*Q)=P^4*L κ Q:=by
 rw[L,L,hasse2_mul,hasse2_fourth,derivative_mul,derivative_fourth]
 ring
theorem L_map (i:K→+*F) (κ P:K[X]) :
  (L κ P).map i=L (κ.map i) (P.map i):=by
 rw[L,L,Polynomial.map_add,Polynomial.map_mul,hasseDeriv_map,derivative_map]
theorem L_third (κ:F[X]) (x:F) (R:F[X])
  (zero:L κ ((X-C x)^3*R)=0):(X-C x)∣R:=by
 let z:=X-C x
 have zn:z≠0:=X_sub_C_ne_zero x
 have zd:z.derivative=1:=by unfold z;simp
 have eq:z*R+z^2*L κ (z*R)=0:=by
  change L κ (z^3*R)=0 at zero
  rw[show z^3*R=z^2*(z*R) by ring,L,hasse2_mul,hasse2_square,derivative_mul (f:=z^2),
   derivative_square,zd] at zero
  unfold L
  linear_combination zero
 have div:z^2∣z*R :=
  ⟨-L κ (z*R),by rw[mul_neg];exact eq_neg_of_add_eq_zero_left eq⟩
 rw[pow_two,mul_dvd_mul_iff_left zn] at div
 exact div
theorem L_residue (κ P:F[X]) (x:F) (pn:P≠0) (zero:L κ P=0) :
  rootMultiplicity x P%4≠3:=by
 intro o
 let r:=rootMultiplicity x P/4
 let z:=X-C x
 have m:rootMultiplicity x P=4*r+3:=by unfold r;omega
 obtain ⟨R,e⟩:=pow_rootMultiplicity_dvd P x
 rw[m,pow_add,mul_comm 4 r,pow_mul,mul_assoc] at e
 have zn:=X_sub_C_ne_zero x
 rw[e,L_four] at zero
 have q:=(mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (pow_ne_zero _ zn))
 obtain ⟨T,eq⟩:=L_third κ x R q
 have d:4*r+4≤ rootMultiplicity x P:=by
  apply (le_rootMultiplicity_iff pn).mpr
  refine ⟨T,?_⟩
  rw[e,eq,pow_add,mul_comm 4 r,pow_mul]
  ring
 omega
theorem at4_four (i:K→+*F) (x:F) {κ P:K[X]} {n:ℤ}
  (h:At4 i x P n) (hn:0≤ n) (hd:n%4=0) :
  At4 i x (L κ P) n∧At4 i x P.derivative n:=by
 by_cases zero:P=0
 ·subst P;simp[L,At4]
 let m:=n.toNat/4
 have m0:n=((m*4:ℕ):ℤ):=by unfold m;omega
 have a:m*4≤ rootMultiplicity x (P.map i):=by
  have d:=h zero
  unfold v4 mult at d
  omega
 obtain ⟨Q,e⟩:=(le_rootMultiplicity_iff (mapN i zero)).mp a
 rw[pow_mul] at e
 constructor
 ·intro ln
  rw[m0,v4,mult,Int.ofNat_le]
  apply (le_rootMultiplicity_iff (mapN i ln)).mpr
  rw[L_map,e,L_four,pow_mul]
  exact dvd_mul_right _ _
 ·intro dn
  rw[m0,v4,mult,Int.ofNat_le]
  apply (le_rootMultiplicity_iff (mapN i dn)).mpr
  rw[←derivative_map,e,derivative_mul,derivative_fourth,zero_mul,zero_add,pow_mul]
  exact dvd_mul_right _ _
end
section
open Family47.Span47
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)
theorem atL (κ P:K[X]) {d:ℤ} (h:At4 i x P d):At4 i x (L κ P) (d-2):=by
 apply At4.add
 ·exact (h.hasse 2).weaken (by omega)
 ·exact ((a40 i x κ).mul h.deriv).weaken (by omega)
theorem delta4 {κ E y:K[X]} (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (n:L κ E≠0) {k:ℤ} (h:At4 i x (Ndom^3*E+y^4) k) :
  k-2≤4*v4 i x Ndom+v4 i x (L κ E) ∧
  (0≤ k → k%4=0 → k≤4*v4 i x Ndom+v4 i x (L κ E)):=by
 let R:=Ndom^3*E+y^4
 have eq:Ndom^4*L κ E=Ndom*L κ R+Ndom.derivative*R.derivative:=by
  rw[←cubic_delta κ Ndom E mh]
  unfold R L
  rw[map_add,hasse2_fourth,derivative_add,derivative_fourth,add_zero,add_zero]
 have lift (b:ℤ) (j:At4 i x (L κ R) b) (p:At4 i x R.derivative b) :
   b≤4*v4 i x Ndom+v4 i x (L κ E):=by
  have e:At4 i x (Ndom^4*L κ E) b:=by
   rw[eq]
   exact (((a40 i x Ndom).mul j).weaken (by omega)).add
    (((a40 i x Ndom.derivative).mul p).weaken (by omega))
  have v:=e (mul_ne_zero (pow_ne_zero _ ndomN) n)
  rw[vmul i x (pow_ne_zero _ ndomN) n,vpow i x ndomN] at v
  exact v
 refine ⟨lift _ (atL i x κ _ h) (h.deriv.weaken (by omega)),?_⟩
 intro hn hd
 obtain ⟨l,r⟩:=at4_four i x (κ:=κ) h hn hd
 exact lift _ l r
private theorem delta_arith (h l g e w c n b:ℤ)
  (h0:0≤ h) (h1:h≤1) (g0:0≤ g) (l0:0≤ l) (e0:0≤ e) (w0:0≤ w) (c0:0≤ c) (b0:0≤ b)
  (node:n=h+l)
  (sharedC:0< c → 0< h → 1≤ w)
  (shared:0< g → 0< h → 3≤ w) (odd:g%2=1 → c=0 → 2≤ w)
  (base:3*e-2≤ b) (lo:6*g+3*e+4*l+3*c+3*h-2≤4*n+b)
  (strong:(6*g+3*e+4*l+3*c+3*h)%4=0 → 6*g+3*e+4*l+3*c+3*h≤4*n+b) :
  6*g+e+c≤ b+w:=by
 by_cases z:g=0
 ·by_cases cpos:0< c
  ·by_cases hs:0< h
   ·have:=sharedC cpos hs
    omega
   omega
  omega
 by_cases hs:0< h
 ·have:=shared (by omega) hs
  omega
 by_cases ec:0< e+c∨2≤w
 ·omega
 have gn:g%2=0:=by
  by_contra ng
  have:=odd (by omega) (by omega)
  omega
 have ez:e=0:=by omega
 have mod:(6*g+3*e+4*l+3*c+3*h)%4=0:=by
  rw[show 6*g+3*e+4*l+3*c+3*h=4*(3*(g/2)+l) by omega]
  simp
 have:=strong mod
 omega
/-- A marked point is a common root of the two primitive coefficients
and the high-site locator. We charge two additional zeros there in each
of the two branches of the rank-three argument. -/
def Marked67 (H g e:K[X]) (A:Finset F):Prop:=
 ∀ y∈A,0<v4 i y H ∧ 0<v4 i y g ∧ 0<v4 i y e

theorem count67 (A S:Finset F) (sub:A⊆S):
 (∑ y∈S,if y∈A then (1:ℤ) else 0)=(A.card:ℤ):=by
 rw[←Finset.sum_filter,show S.filter (·∈A)=A from by
    ext y
    simp only[Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨sub h,h⟩⟩]
 simp

theorem count68 (A S:Finset F) (sub:A⊆S):
 (∑ y∈S,if y∈A then (2:ℤ) else 0)=2*(A.card:ℤ):=by
 rw[←Finset.sum_filter,show S.filter (·∈A)=A from by
    ext y
    simp only[Finset.mem_filter]
    exact ⟨And.right,fun h=>⟨sub h,h⟩⟩]
 simp [mul_comm]

theorem delta_value {H l g e w c y κ:K[X]} {A:Finset F} (marks:Marked67 i H g e A) (hl:H*l=Ndom)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (dv:g^6*e^3*l^4*c^3*H^3∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (n:L κ ((g*c)^2*e^3*l*w)≠0)
  (sharedC:0< v4 i x c → 0< v4 i x H → 1≤ v4 i x w)
  (shared:0< v4 i x g → 0< v4 i x H → 3≤ v4 i x w)
  (odd:v4 i x g%2=1 → v4 i x c=0 → 2≤ v4 i x w) :
  6*v4 i x g+v4 i x e+v4 i x c+(if x∈A then 2 else 0)≤ v4 i x (L κ ((g*c)^2*e^3*l*w))+v4 i x w:=by
 have hn:=left_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have ln:=right_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have node:v4 i x Ndom=v4 i x H+v4 i x l:=by rw[←hl,vmul i x hn ln]
 have d:At4 i x (Ndom^3*((g*c)^2*e^3*l*w)+y^4) (6*v4 i x g+3*v4 i x e+4*v4 i x l+3*v4 i x c+3*v4 i x H):=by
  obtain ⟨r,re⟩:=dv
  rw[re]
  exact (((((((a4 i x g).pow 6).mul ((a4 i x e).pow 3)).mul ((a4 i x l).pow 4)).mul ((a4 i x c).pow 3)).mul ((a4 i x H).pow 3)).mul
   (a40 i x r)).weaken (by omega)
 obtain ⟨lo,more⟩:=delta4 i x mh n d
 have a:At4 i x ((g*c)^2*e^3*l*w) (3*v4 i x e):=by
  exact ((((a40 i x ((g*c)^2)).mul ((a4 i x e).pow 3)).mul (a40 i x l)).mul
   (a40 i x w)).weaken (by omega)
 have c0:=vnn i x c
 have g0:=vnn i x g
 have e0:=vnn i x e
 have l0:=vnn i x l
 have h1:=vnode i x
 have hh:=vnn i x H
 by_cases hit:x∈A
 ·obtain ⟨h₁,g₁,e₁⟩:=marks x hit
  have w₁:=shared g₁ h₁
  rw[if_pos hit]
  omega
 rw[if_neg hit,add_zero]
 exact delta_arith _ _ _ _ _ _ _ _ (vnn i x H) (by omega) g0 l0 e0 (vnn i x w)
  (vnn i x c) (vnn i x _) node sharedC shared odd (atL i x κ _ a n) lo (more (by omega))
end
end Rank3
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1000000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Rank3
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F)
theorem denom_le_one (x:F) (e:K[X]) (en:e≠0):v4 i x (denominator e)≤1:=by
 by_contra! h
 obtain ⟨a,b⟩:=(vtwo i x (denominator_nonzero_and_relation e en).1).mp h
 obtain ⟨u,v,c⟩:=reduced_coprime e en
 have t:=congrArg (fun p:K[X] => (p.map i).eval x) c
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,eval_add,eval_mul,
  a,b,mul_zero,add_zero,eval_one] at t
 exact zero_ne_one t
private theorem denom_dvd {A:Type*} [Field A] [CharP A 2] (e:A[X]) (en:e≠0) :
  denominator e∣e:=by
 let r:=EuclideanDomain.gcd e e.derivative
 have re:r∣e:=EuclideanDomain.gcd_dvd_left _ _
 have rn:=ne_zero_of_dvd_ne_zero en re
 exact ⟨r,by rw[mul_comm];exact (EuclideanDomain.mul_div_cancel' rn re).symm⟩
theorem denom_cost (x:F) {H l g e w c κ:K[X]} {A:Finset F} (marks:Marked67 i H g e A)
  (shared:0<v4 i x g → 0<v4 i x H → 3≤v4 i x w)
  (ln:l≠0) (gn:g≠0) (en:e≠0) (wn:w≠0) (cn:c≠0)
  (zero:L κ ((g*c)^2*e^3*l*w)=0)
  (same:0<v4 i x c→0<v4 i x e→1≤v4 i x w)
  (odd:v4 i x g%2=1 → v4 i x c=0 → 2≤ v4 i x w) :
  2*v4 i x (denominator e)+(if x∈A then 2 else 0)≤v4 i x e+v4 i x l+v4 i x w:=by
 have d0:=vnn i x (denominator e)
 have d1:=denom_le_one i x e en
 have de:=vdvd i x en (denom_dvd e en)
 have c0:=vnn i x c
 have l0:=vnn i x l
 have w0:=vnn i x w
 by_cases hit:x∈A
 ·obtain ⟨h₁,g₁,e₁⟩:=marks x hit
  have w₁:=shared g₁ h₁
  rw[if_pos hit]
  omega
 rw[if_neg hit,add_zero]
 by_contra! bad
 have cn0:v4 i x c=0:=by by_contra neq;have:=same (by omega) (by omega);omega
 have ne:v4 i x g%2=0:=by
  by_contra h
  have:=odd (by omega) (by omega)
  omega
 have ec:v4 i x e=1:=by omega
 have ln0:v4 i x l=0:=by omega
 have wn0:v4 i x w=0:=by omega
 have p:=mul_ne_zero (pow_ne_zero 2 (mul_ne_zero gn cn)) (pow_ne_zero 3 en)
 have pl:=mul_ne_zero p ln
 have plw:=mul_ne_zero pl wn
 have z:=congrArg (Polynomial.map i) zero
 rw[L_map,Polynomial.map_zero] at z
 have o:=L_residue _ _ x (mapN i plw) z
 have m:v4 i x ((g*c)^2*e^3*l*w)=2*v4 i x g+3:=by
  rw[vmul i x pl wn,vmul i x p ln,vmul i x (pow_ne_zero _ (mul_ne_zero gn cn))
   (pow_ne_zero _ en),vpow i x (mul_ne_zero gn cn),vpow i x en,vmul i x gn cn]
  omega
 unfold v4 mult at m ne
 omega
theorem flat_of_cost [IsAlgClosed F] {H l g e w c y κ:K[X]} {A:Finset F}
  (marks:Marked67 i H g e A)
  (hl:H*l=Ndom) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (cap:L κ ((g*c)^2*e^3*l*w)≠0 →
   (L κ ((g*c)^2*e^3*l*w)).natDegree+w.natDegree<6*g.natDegree+e.natDegree+c.natDegree+2*A.card)
  (dv:g^6*e^3*l^4*c^3*H^3∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (sharedC:∀x:F,0< v4 i x c → 0< v4 i x H → 1≤ v4 i x w)
  (shared:∀x:F,0< v4 i x g → 0< v4 i x H → 3≤ v4 i x w)
  (odd:∀x:F,v4 i x g%2=1 → v4 i x c=0 → 2≤ v4 i x w) :
  L κ ((g*c)^2*e^3*l*w)=0:=by
 by_contra ne
 let E:=(g*c)^2*e^3*l*w
 let S:=(g.map i).roots.toFinset ∪ (e.map i).roots.toFinset ∪ (c.map i).roots.toFinset ∪ A
 have b:=Finset.sum_le_sum (s:=S) (fun x _ => delta_value i x marks hl mh dv ne (sharedC x) (shared x) (odd x))
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   ←Finset.mul_sum,count68 A S Finset.subset_union_right,
   vFull i g S ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left),
   vFull i e S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left),
   vFull i c S (Finset.subset_union_right.trans Finset.subset_union_left)] at b
 have kl:=vSum i (L κ E) S
 have kw:=vSum i w S
 have:=cap ne
 unfold E at kl
 omega
theorem rank3_impossible [IsAlgClosed F] {H l g e w c y κ:K[X]} {A:Finset F}
  (marks:Marked67 i H g e A)
  (hl:H*l=Ndom) (gn:g≠0) (en:e≠0) (wn:w≠0) (cn:c≠0)
  (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (cap:L κ ((g*c)^2*e^3*l*w)≠0 →
   (L κ ((g*c)^2*e^3*l*w)).natDegree+w.natDegree<6*g.natDegree+e.natDegree+c.natDegree+2*A.card)
  (wide:e.natDegree+l.natDegree+w.natDegree<2*(denominator e).natDegree+2*A.card)
  (dv:g^6*e^3*l^4*c^3*H^3∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (sharedC:∀x:F,0< v4 i x c → (0< v4 i x H∨0< v4 i x e) → 1≤ v4 i x w)
  (shared:∀x:F,0< v4 i x g → 0< v4 i x H → 3≤ v4 i x w)
  (odd:∀x:F,v4 i x g%2=1 → v4 i x c=0 → 2≤ v4 i x w):False:=by
 have ln:=right_ne_zero_of_mul (show H*l≠0 by rw[hl];exact ndomN)
 have z:=flat_of_cost i marks hl kd mh cap dv (fun x u v=>sharedC x u (.inl v)) shared odd
 let S:=((denominator e).map i).roots.toFinset ∪ A
 have d:=Finset.sum_le_sum (s:=S) (fun x _ => denom_cost i x marks (shared x) ln gn en wn cn z (fun u v=>sharedC x u (.inr v)) (odd x))
 rw[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
   count68 A S Finset.subset_union_right,vFull i (denominator e) S Finset.subset_union_left] at d
 have he:=vSum i e S
 have hc:=vSum i c S
 have hl:=vSum i l S
 have hw:=vSum i w S
 omega
end Rank3
theorem rank3_value47 (H l g e w c y κ:K[X]) {A:Finset L₀}
  (marks:Rank3.Marked67 ι₀ H g e A)
  (hl:H*l=Ndom) (gn:g≠0) (en:e≠0) (wn:w≠0) (cn:c≠0)
  (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (cap:L κ ((g*c)^2*e^3*l*w)≠0 →
   (L κ ((g*c)^2*e^3*l*w)).natDegree+w.natDegree<6*g.natDegree+e.natDegree+c.natDegree+2*A.card)
  (wide:e.natDegree+l.natDegree+w.natDegree<2*(denominator e).natDegree+2*A.card)
  (dv:g^6*e^3*l^4*c^3*H^3∣Ndom^3*((g*c)^2*e^3*l*w)+y^4)
  (sharedC:∀x:L₀,0< rootMultiplicity x (c.map ι₀) → (0< rootMultiplicity x (H.map ι₀)∨0< rootMultiplicity x (e.map ι₀)) →
   1≤ rootMultiplicity x (w.map ι₀))
  (shared:∀x:L₀,0< rootMultiplicity x (g.map ι₀) → 0< rootMultiplicity x (H.map ι₀) →
   3≤ rootMultiplicity x (w.map ι₀))
  (odd:∀x:L₀,rootMultiplicity x (g.map ι₀)%2=1 → rootMultiplicity x (c.map ι₀)=0 →
   2≤ rootMultiplicity x (w.map ι₀)):False:=by
 refine Rank3.rank3_impossible ι₀ marks hl gn en wn cn kd mh cap wide dv ?_ ?_ ?_
 ·intro x
  have:=sharedC x
  unfold v4 mult
  omega
 ·intro x
  have:=shared x
  unfold v4 mult
  omega
 ·intro x
  have:=odd x
  unfold v4 mult
  omega
end
section
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)
section
structure Tangent (l:a.Link) where
 s:K[X]
 n:Vec
 sn:s≠0
 deriv:(a.p false*a.p true).derivative=s^2
 nd:∀ i,(a.g*a.p i*l.L).derivative=n i^2
namespace Link
variable {a} (l:a.Link)
theorem tangent (nz:(a.p false*a.p true).derivative≠0):Nonempty (a.Tangent l):=by
 obtain ⟨s,hs⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (a.p false*a.p true))
 have sn:s≠0:=by intro z;rw[hs,z,zero_pow (by decide:(2:ℕ)≠0)] at nz;exact nz rfl
 have sqd (i:Bool):∃n:K[X],(a.g*a.p i*l.L).derivative=n^2 :=
  (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero _)
 choose n hn using sqd
 exact ⟨s,n,sn,hs,hn⟩
end Link
namespace Tangent
variable {a} {l:a.Link} (b:a.Tangent l)
noncomputable def T:=a.g*b.s
theorem tn:b.T≠0:=mul_ne_zero a.gn b.sn
theorem sd:b.s.natDegree≤ht a.p:=by
 have u:=(natDegree_derivative_le (a.p false*a.p true)).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 rw[b.deriv,natDegree_pow] at u
 have:=at_le a.p false
 have:=at_le a.p true
 omega
theorem td:b.T.natDegree≤a.g.natDegree+ht a.p :=
 natDegree_mul_le.trans (Nat.add_le_add_left b.sd _)
theorem ns (i:Bool) :
  2*(b.n i).natDegree≤a.g.natDegree+ht a.p+l.L.natDegree:=by
 have u:=(natDegree_derivative_le (a.g*a.p i*l.L)).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
 rw[b.nd,natDegree_pow] at u
 exact u.trans (Nat.add_le_add_right
  (natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)) _)
theorem sumD (p:Vec) (z:K[X]) :
  det p (fun i => (p i*z).derivative)=(p false*p true).derivative*z:=by
 unfold det
 simp only[derivative_mul]
 linear_combination p false*p true*z.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem nsum:det a.p (V47.sq b.n)=a.g*b.s^2*l.L:=by
 have e:V47.sq b.n=(fun i => (a.p i*(a.g*l.L)).derivative):=by
  funext i
  change b.n i^2=_
  rw[←b.nd,mul_right_comm,mul_comm (a.g*l.L)]
 rw[e,sumD,b.deriv]
 ring
noncomputable def R (l:a.Link):Vec:=fun i => (a.g*a.p i*l.err).derivative
theorem rsum:det a.p (R l)=b.T*b.s*l.err:=by
 have e:R l=(fun i => (a.p i*(a.g*l.err)).derivative):=by
  funext i
  rw[R,mul_right_comm,mul_comm (a.g*l.err)]
 rw[e,sumD,b.deriv,T]
 ring
theorem prodB (i:Bool):a.p i*a.B=
  (a.p false*a.p true)*(msg47 f i)^2+(a.p i*msg47 f (!i))^2:=by
 unfold B det V47.sq
 cases i<;>simp only[Bool.not_true,Bool.not_false]<;>ring
theorem shift (i:Bool) :
  b.n i^2=b.T^2*(msg47 f i)^2+f.H^2*R l i:=by
 have e:a.g*a.p i*l.L=a.g^2*(a.p i*a.B)+(a.g*a.p i*l.err)*f.H^2:=by
  rw[l.low];ring
 rw[←b.nd,e,prodB,map_add,derivative_mul,derivative_square,zero_mul,zero_add,
  map_add,derivative_square,add_zero,derivative_mul,derivative_square,mul_zero,
  add_zero,b.deriv,derivative_mul,derivative_square,mul_zero,add_zero]
 unfold T R
 ring
end Tangent
end
namespace Tangent
variable {a} {l:a.Link} (b:a.Tangent l)
section
noncomputable def A:Mat:=fun i j =>
  b.T^4*a.M i j+a.e*a.p j*(b.n i)^4+f.H*(a.g*a.d i)*b.T^2*(b.n j)^2
theorem row_zero (i:Bool):det a.p (b.A i)=0:=by
 have h:det a.p (a.M i)=f.H*a.d i*l.L:=l.rel i
 have k:=b.nsum
 unfold det V47.sq at k
 unfold det at h
 unfold det A
 unfold T
 linear_combination
  (a.g*b.s)^4*h+f.H*(a.g*a.d i)*(a.g*b.s)^2*k +
  (a.p true*a.e*a.p false*b.n i^4+f.H*a.d i*l.L*(a.g*b.s)^4)*CharTwo.two_eq_zero (R:=K[X])
theorem shift4 (i:Bool) :
  b.n i^4=b.T^4*(msg47 f i)^4+f.H^4*(R l i)^2:=by
 rw[show b.n i^4=(b.n i^2)^2 by ring,b.shift,add_pow_char _ _ 2];ring
theorem project (i j:Bool):∃ z:K[X],
  b.A i j=f.H^3*(b.T^4*z+f.H*a.e*a.p j*(R l i)^2+a.g*a.d i*b.T^2*R l j):=by
 obtain ⟨z,eq⟩:=a.jet i j
 refine ⟨z,?_⟩
 unfold A M
 rw[b.shift4,b.shift]
 linear_combination b.T^4*eq
theorem extract:∃ W:Vec,∀i j,b.A i j=f.H^3*a.p j*W i:=by
 have single (i:Bool):∃r:K[X],∀j,b.A i j=f.H^3*a.p j*r:=by
  obtain ⟨k,hk⟩:=a.pp.factor (b.row_zero i)
  have div:f.H^3∣k:=by
   apply a.pp.remove
   intro j
   rw[←hk]
   obtain ⟨z,w⟩:=b.project i j
   rw[w]
   exact dvd_mul_right _ _
  obtain ⟨r,hr⟩:=div
  exact ⟨r,fun j => by rw[hk,hr];ring⟩
 choose W h using single
 exact ⟨W,h⟩
theorem reduceW {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i)
  (i j:Bool):b.T^2∣a.p j*W i-f.H*a.e*a.p j*(R l i)^2:=by
 obtain ⟨z,h⟩:=b.project i j
 rw[e,mul_assoc] at h
 have k:=mul_left_cancel₀ (pow_ne_zero _ f.hn) h
 refine ⟨b.T^2*z+a.g*a.d i*R l j,?_⟩
 linear_combination k
theorem divW {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i) :
  b.T^2∣det (V47.sq a.p) W:=by
 apply a.pp.remove
 intro j
 obtain ⟨u,h⟩:=b.reduceW e false j
 obtain ⟨v,k⟩:=b.reduceW e true j
 have rr:=congrArg (fun x:K[X] => x^2) b.rsum
 unfold det at rr
 rw[add_pow_char _ _ 2] at rr
 refine ⟨(a.p true)^2*u+(a.p false)^2*v+f.H*a.e*a.p j*(b.s*l.err)^2,?_⟩
 unfold det V47.sq
 linear_combination a.p true^2*h+a.p false^2*k+f.H*a.e*a.p j*rr
end
section
theorem contracted {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i)
  {U:K[X]} (hu:det (V47.sq a.p) W=b.T^2*U) (j:Bool) :
  f.H^3*a.p j*U =
   b.T^2*det (V47.sq a.p) (col a.M j)+a.e*a.p j*b.s^2*l.L^2+
   f.H*a.g*det (V47.sq a.p) a.d*(b.n j)^2:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 b.tn)
 have h:=e false j
 have k:=e true j
 have nd:=congrArg (fun x:K[X] => x^2) b.nsum
 unfold det V47.sq at hu nd ⊢
 rw[add_pow_char _ _ 2] at nd
 unfold A at h k
 unfold col
 unfold T at h k hu ⊢
 linear_combination -(a.p true)^2*h-(a.p false)^2*k-f.H^3*a.p j*hu+a.e*a.p j*nd
private theorem three_lt {x y z:K[X]} {n:ℕ}
  (a:x.natDegree< n) (b:y.natDegree< n) (c:z.natDegree< n) :
  (x+y+z).natDegree< n :=
 (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt (max_lt a b)) c)
private theorem mult4 (x y z w:K[X]) :
  (x*y*z*w).natDegree≤ x.natDegree+y.natDegree+z.natDegree+w.natDegree :=
 natDegree_mul_le.trans (Nat.add_le_add_right
  (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)) _)
set_option maxHeartbeats 2600000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
/-- Outside the two residual factors of the middle coefficient, each
triple site uses a root of the terminal polynomial. Choose the parameter
of maximal pencil degree before counting the residual factors. -/
private theorem support67 (hard:f.Hard) (hq:q=1∨q=2) (hs:100000000≤S.card)
   (bn:∀ z∈S,f.b z≠0) (P:K[X])
   (tiny:∀ x:L₀, v4 ι₀ x f.H=1 → 2≤v4 ι₀ x a.g → 1≤v4 ι₀ x P):
   a.e.natDegree+ht a.p+1777902≤f.H.natDegree+ht a.d+P.natDegree:=by
 obtain ⟨_,_,r,costs⟩:=hard
 have card:=a.t.card
 obtain ⟨z,hz,px⟩:=ht_point a.p hq (by omega:4≤a.t.I₀.card) false
 change ht a.p≤(atx a.p (zc47 q z)).natDegree at px
 have mem:=a.t.sub hz
 obtain ⟨u,ha,hb,_⟩:=a.factored z hz
 obtain ⟨_,D,s,fa,fb,_,hh,cap,_⟩:=costs z mem
 have az:=f.an z mem
 have bz:=bn z mem
 have be:D.gj 1≠0:=by rw[←fb];exact mul_ne_zero f.hn bz
 rw[ha] at az
 rw[hb] at bz
 have un:=left_ne_zero_of_mul (left_ne_zero_of_mul az)
 let R:=atx a.d ((zc47 q z)^2)
 have rn:R≠0:=right_ne_zero_of_mul bz
 let F:=loc (Frame.triple49 D)
 let J:=(F.map ι₀).roots.toFinset
 have hd:F∣f.H:=by
  rw[hh]
  apply Finset.prod_dvd_prod_of_subset
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide:2≤3) (Finset.mem_filter.mp hj).2⟩
 have point (x:L₀) (_hx:x∈J):
    v4 ι₀ x F≤v4 ι₀ x u+v4 ι₀ x R+v4 ι₀ x P:=by
  have pv:=vnn ι₀ x P
  have rv:=vnn ι₀ x R
  have uv:=vnn ι₀ x u
  by_cases hit:0<v4 ι₀ x F
  case neg => omega
  have tv:=Frame.vtriple49 ι₀ x hit
  change v4 ι₀ x Ndom=1∧v4 ι₀ x F=1 at tv
  have hpos:=hit.trans_le (vdvd ι₀ x f.hn hd)
  have hlim:=vdvd ι₀ x ndomN (show f.H∣Ndom by rw[←r.hl];exact dvd_mul_right _ _)
  have h1:v4 ι₀ x f.H=1:=by omega
  obtain ⟨j,hj,hj'⟩:=vloc (A:=Frame.triple49 D) ι₀ x hit
  obtain ⟨_,_,b1,_⟩:=Frame.shiftCore52 (S:=s) ι₀ x be j hj' (Finset.mem_filter.mp hj).2
  have bx:D.gj 1=f.H*(u*a.g*R):=by rw[←fb,hb]
  rw[bx,vmul ι₀ x f.hn bz,vmul ι₀ x (mul_ne_zero un a.gn) rn,vmul ι₀ x un a.gn] at b1
  by_cases hg:2≤v4 ι₀ x a.g
  ·have:=tiny x h1 hg
   omega
  omega
 have bound:=Finset.sum_le_sum (s:=J) point
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,vFull ι₀ F J Finset.Subset.rfl] at bound
 have upd:=vSum ι₀ u J
 have rd:=vSum ι₀ R J
 have pd:=vSum ι₀ P J
 have fd:F.natDegree=D.n3:=Frame.triple_degree49
 have dx:R.natDegree≤ht a.d:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,zc47_deg])
 have low:=congrArg natDegree hh
 rw[loc_deg,nativeHighSites_card] at low
 have size:=D.n_sum_eq_N
 norm_num[N] at size
 have price:=cap.2.2.2.1
 have cost:=(degABC D).1
 rw[←fa,ha,natDegree_mul (mul_ne_zero un a.en) (right_ne_zero_of_mul az),natDegree_mul un a.en] at cost
 have upper:=cap.1
 clear * - upper price bound upd rd pd fd dx low size cost px
 omega
private theorem orderN67 (x:L₀) (hh:v4 ι₀ x f.H=1) (hg:2≤v4 ι₀ x a.g) (i:Bool):
    At4 ι₀ x (b.n i^2) 2:=by
 have hv:At4 ι₀ x f.H 1:=fun _=>hh.ge
 have gv:At4 ι₀ x a.g 2:=fun _=>hg
 have tv:At4 ι₀ x b.T 2:=gv.mul (a40 _ _ b.s)
 rw[b.shift]
 exact (((tv.pow 2).mul (a40 _ _ _)).weaken (by decide)).add
    (((hv.pow 2).mul (a40 _ _ _)).weaken (by decide))
private theorem orderU67 {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i)
  {U:K[X]} (hu:det (V47.sq a.p) W=b.T^2*U) (un:U≠0)
  (x:L₀) (hh:v4 ι₀ x f.H=1) (hg:2≤v4 ι₀ x a.g):1≤v4 ι₀ x U:=by
 obtain ⟨j,pn,p0⟩:=a.alive x
 have hv:At4 ι₀ x f.H 1:=fun _=>hh.ge
 have gv:At4 ι₀ x a.g 2:=fun _=>hg
 have tv:At4 ι₀ x b.T 2:=gv.mul (a40 _ _ b.s)
 have lv:At4 ι₀ x l.L 2:=by
  rw[l.low]
  exact (gv.mul (a40 _ _ _)).add (((hv.pow 2).mul (a40 _ _ _)).weaken (by decide))
 have high:At4 ι₀ x (f.H^3*a.p j*U) 4:=by
  rw[b.contracted e hu j]
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((tv.pow 2).mul (a40 _ _ _)).weaken (by decide)
  ·exact ((a40 _ _ _).mul (lv.pow 2)).weaken (by decide)
  ·exact ((((hv.mul gv).mul (a40 _ _ _)).mul (b.orderN67 x hh hg j))).weaken (by decide)
 have vt:=high (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.hn) pn) un)
 rw[vmul ι₀ x (mul_ne_zero (pow_ne_zero 3 f.hn) pn) un,vmul ι₀ x (pow_ne_zero 3 f.hn) pn,
   vpow ι₀ x f.hn,hh,p0] at vt
 norm_num at vt
 omega
include b in
private theorem orderW67 {W:Vec} (e:∀i j,b.A i j=f.H^3*a.p j*W i)
   {w:K[X]} (ew:∀i,W i=(V47.sq a.p) i*w) (wn:w≠0)
   (x:L₀) (hh:v4 ι₀ x f.H=1) (hg:2≤v4 ι₀ x a.g):1≤v4 ι₀ x w:=by
 obtain ⟨j,pn,p0⟩:=a.alive x
 have hv:At4 ι₀ x f.H 1:=fun _=>hh.ge
 have gv:At4 ι₀ x a.g 2:=fun _=>hg
 have tv:At4 ι₀ x b.T 2:=gv.mul (a40 _ _ b.s)
 have nv:=b.orderN67 x hh hg j
 have high:At4 ι₀ x (b.A j j) 4:=by
  unfold A
  refine At4.add (At4.add ?_ ?_) ?_
  ·exact ((tv.pow 4).mul (a40 _ _ _)).weaken (by decide)
  ·rw[show b.n j^4=(b.n j^2)^2 by ring]
   exact ((a40 _ _ _).mul (nv.pow 2)).weaken (by decide)
  ·exact (((a40 _ _ _).mul (tv.pow 2)).mul nv).weaken (by decide)
 rw[e,ew] at high
 unfold V47.sq at high
 have hp:=mul_ne_zero (pow_ne_zero 3 f.hn) pn
 have sq:=pow_ne_zero 2 pn
 have vt:=high (mul_ne_zero hp (mul_ne_zero sq wn))
 rw[vmul ι₀ x hp (mul_ne_zero sq wn),vmul ι₀ x (pow_ne_zero 3 f.hn) pn,
    vmul ι₀ x sq wn,vpow ι₀ x f.hn,vpow ι₀ x pn,hh,p0] at vt
 norm_num at vt
 omega
theorem low_cross (j:Bool) (fg:a.g.natDegree+ht a.d+1730102≤f.H.natDegree) (fence:a.e.natDegree+ht a.p+1744604≤f.H.natDegree)
  {m:ℕ} (charge:a.e.natDegree+ht a.p+1777902≤f.H.natDegree+ht a.d+m) :
  (b.T^2*det (V47.sq a.p) (col a.M j)+a.e*a.p j*b.s^2*l.L^2+
   f.H*a.g*det (V47.sq a.p) a.d*(b.n j)^2).natDegree <
   3*f.H.natDegree+ht a.p+m:=by
 have h:=f.hd
 have e:=a.pe
 have g:=a.dg
 have td:=b.td
 have sd:=b.sd
 have ld:=l.ld
 have pj:=at_le a.p j
 apply three_lt
 ·have c:ht (col a.M j)≤2449696+f.H.natDegree:=le_ht (fun i => a.cf i j)
  have u:=det_deg (V47.sq a.p) (col a.M j)
  rw[ht_sq] at u
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow]
  omega
 ·apply (mult4 _ _ _ _).trans_lt
  rw[natDegree_pow,natDegree_pow]
  omega
 ·have u:=det_deg (V47.sq a.p) a.d
  rw[ht_sq] at u
  have:=b.ns j
  apply (mult4 _ _ _ _).trans_lt
  rw[natDegree_pow]
  omega
theorem low_A (i j:Bool) (fg:a.g.natDegree+ht a.d+1730102≤f.H.natDegree) (fence:a.e.natDegree+ht a.p+1744604≤f.H.natDegree)
  {m:ℕ} (charge:a.e.natDegree+ht a.p+1777902≤f.H.natDegree+ht a.d+m) :
  (b.A i j).natDegree<3*f.H.natDegree+3*ht a.p+m:=by
 have h:=f.hd
 have hu:=f.hu
 have e:=a.pe
 have g:=a.dg
 have td:=b.td
 have ld:=l.ld
 have pj:=at_le a.p j
 have di:=at_le a.d i
 have ni:=b.ns i
 have nj:=b.ns j
 unfold A
 apply three_lt
 ·have c:=a.cf i j
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow]
  omega
 ·apply (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_mul_le _)).trans_lt
  rw[natDegree_pow]
  omega
 ·have dg:(a.g*a.d i).natDegree≤a.g.natDegree+(a.d i).natDegree:=natDegree_mul_le
  apply (mult4 _ _ _ _).trans_lt
  rw[natDegree_pow,natDegree_pow]
  omega
include b in
theorem impossible (hq:q=1∨q=2) (hs:100000000≤ S.card) (hard:f.Hard) (bn:∀z∈S,f.b z≠0) (fg:a.g.natDegree+ht a.d+1730102≤f.H.natDegree):False:=by
 have fence:a.e.natDegree+ht a.p+1744604≤f.H.natDegree:=by
  have:=a.t.card
  have ge (z:K) (hz:z∈a.t.I₀):
    a.e.natDegree+(atx a.p (zc47 q z)).natDegree+1744604≤f.H.natDegree:=by
   obtain ⟨m,ha,_⟩:=a.factored z hz
   have an:=f.an z (a.t.sub hz)
   have d:=f.support z (a.t.sub hz)
   rw[ha] at an d
   have hn:=left_ne_zero_of_mul an
   rw[natDegree_mul hn (right_ne_zero_of_mul an),natDegree_mul (left_ne_zero_of_mul hn) a.en] at d
   omega
  have sl:4≤a.t.I₀.card:=by omega
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0<a.t.I₀.card)
  have:=ge z hz
  have le:ht a.p≤f.H.natDegree-1744604-a.e.natDegree:=by
   apply linearDeg _ hq sl
   intro y hy
   have:=ge y hy
   omega
  omega
 obtain ⟨W,e⟩:=b.extract
 obtain ⟨U,u⟩:=b.divW e
 obtain ⟨j,pn,pd⟩:=a.pp.live
 have hn:=pow_ne_zero 3 f.hn
 have uz:U=0:=by
  by_contra un
  have c:=b.low_cross j fg fence (support67 (a:=a) hard hq hs bn U (b.orderU67 e u un))
  rw[←b.contracted e u,natDegree_mul (mul_ne_zero hn pn) un,natDegree_mul hn pn,
   natDegree_pow,pd] at c
  omega
 rw[uz,mul_zero] at u
 obtain ⟨w,ew⟩:=a.pp.squared.factor u
 have wz:w=0:=by
  by_contra wn
  have c:=b.low_A j j fg fence (support67 (a:=a) hard hq hs bn w (b.orderW67 e ew wn))
  rw[e,ew] at c
  unfold V47.sq at c
  rw[natDegree_mul (mul_ne_zero hn pn) (mul_ne_zero (pow_ne_zero _ pn) wn),
   natDegree_mul hn pn,natDegree_mul (pow_ne_zero _ pn) wn,natDegree_pow,natDegree_pow,pd] at c
  omega
 apply a.root_out hs b.n b.T b.tn
 intro i k
 change b.A i k=0
 rw[e,ew,wz,mul_zero,mul_zero]
end
end Tangent
end Duo47
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthVDeg47

section UnitGroupOfFourthShiftRatio47
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 4200000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
/-- At a triple site, either both core coefficients vanish or the site
uses up a root of the residual factor of a or of the linear factor of b. -/
private theorem markCount67 {D:KerD45Data} (s:KerD45Syzygy D)
    {H u g e r p:K[X]} (en:e≠0) (gn:g≠0) (pn:p≠0) (rn:r≠0)
    (hl:H*u=Ndom) (hh:H=loc (nativeHighSites D))
    (ha:D.gj 2=e*p) (hb:∃ b:K[X],b∣p∧D.gj 1=H*(b*g)*r)
    (bn:D.gj 1≠0):
    ∃ A:Finset L₀,Rank3.Marked67 ι₀ H g e A∧D.n3≤A.card+p.natDegree+r.natDegree:=by
 let F:=loc (Frame.triple49 D)
 let T:=(F.map ι₀).roots.toFinset
 let A:=T.filter (fun x=>0<v4 ι₀ x H∧0<v4 ι₀ x g∧0<v4 ι₀ x e)
 refine ⟨A,fun x h=>(Finset.mem_filter.mp h).2,?_⟩
 have ad:A⊆T:=Finset.filter_subset _ _
 have hn:H≠0:=left_ne_zero_of_mul (show H*u≠0 by rw[hl];exact ndomN)
 have hd:F∣H:=by
  rw[hh]
  apply Finset.prod_dvd_prod_of_subset
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_trans (by decide:2≤3) (Finset.mem_filter.mp hj).2⟩
 have point (x:L₀) (hx:x∈T):
    v4 ι₀ x F≤(if x∈A then (1:ℤ) else 0)+v4 ι₀ x p+v4 ι₀ x r:=by
  have pv:=vnn ι₀ x p
  have rv:=vnn ι₀ x r
  by_cases hit:0<v4 ι₀ x F
  case neg => split <;> omega
  have tv:=Frame.vtriple49 ι₀ x hit
  change v4 ι₀ x Ndom=1∧v4 ι₀ x F=1 at tv
  have hpos:=hit.trans_le (vdvd ι₀ x hn hd)
  by_cases good:x∈A
  ·rw[if_pos good];omega
  rw[if_neg good]
  by_contra! bad
  obtain ⟨j,hj,hj'⟩:=vloc (A:=Frame.triple49 D) ι₀ x hit
  obtain ⟨_,_,b,a⟩:=Frame.shiftCore52 (S:=s) ι₀ x bn j hj' (Finset.mem_filter.mp hj).2
  rw[ha,vmul ι₀ x en pn] at a
  have hlim:=vdvd ι₀ x ndomN (show H∣Ndom by rw[←hl];exact dvd_mul_right _ _)
  have gpos:0<v4 ι₀ x g:=by
   obtain ⟨v,vd,eq⟩:=hb
   have vn:=ne_zero_of_dvd_ne_zero pn vd
   have hv:=vdvd ι₀ x pn vd
   rw[eq,vmul ι₀ x (mul_ne_zero hn (mul_ne_zero vn gn)) rn,vmul ι₀ x hn (mul_ne_zero vn gn),vmul ι₀ x vn gn] at b
   omega
  exact good (Finset.mem_filter.mpr ⟨hx,hpos,gpos,by omega⟩)
 have bound:=Finset.sum_le_sum (s:=T) point
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Rank3.count67 A T ad,vFull ι₀ F T Finset.Subset.rfl] at bound
 have pd:=vSum ι₀ p T
 have rd:=vSum ι₀ r T
 have fd:F.natDegree=D.n3:=Frame.triple_degree49
 omega

theorem band_values47 (k den mid e g p d c l h r x w a t paid:ℕ)
  (pick:(4*k+l≤1048577+den∨7*k≤1420300+3*den)∧4*k+l≤1057644+den∧k+l≤367050)
  (dues:2210*e+2496*l≤312258000+1210*(paid+d+k))
  (hl:h+l=2097152) (ad:e+p+l≤ k) (bd:g+d≤ k) (cd:c+l≤4194300+k)
  (ps:den+p+l≤ k) (wide:den+e+p+l≤ k+t) (wide2:den+g+d≤ k+t)
  (ub:t≤ e) (md:mid+e+p+l≤ k+g+d) (rd:r+h+d≤ c+p∨r=0)
  (xd:x≤2*p+d) (aa:a+h≤ max (2*g+2*p+c) (e+p+2*r)∨a=0)
  (ww:w+3*h+3*p≤ max (max (6*g+2*x+c) (e+p+2*a)) (h+4*g+d+x+a)):
  2*e+l+2*x+w+max (2*g+x+c) (h+d+a)<3*h+3*p+2*paid∧e+l+w<2*t+2*paid:=by
 rcases pick with ⟨pick|pick,cap,sz⟩ <;> lia
end
section
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)
namespace Project
variable {a} {l:a.Link} (b:a.Project l)
private theorem compression (κ p E W₀ R:K[X])
  (pn:p≠0) (dp:p.derivative=0)
  (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (eq:p*(Ndom^3*(p^2*E)+W₀^4)=R)
  (nz:L κ E≠0):
  3*2097152+3*p.natDegree+(L κ E).natDegree≤ R.natDegree:=by
 let V:=Ndom^3*(p^2*E)+W₀^4
 have sm:L κ (p^2*E)=p^2*L κ E:=by
  unfold L
  rw[hasse2_mul,hasse2_square,dp,derivative_mul,derivative_square]
  ring
 have ident:Ndom^4*(p^2*L κ E)=Ndom*L κ V+Ndom.derivative*V.derivative:=by
  rw[←sm,←Span47.cubic_delta κ Ndom _ mh]
  unfold L V
  rw[map_add,hasse2_fourth,derivative_add,derivative_fourth,add_zero,add_zero]
 have vn:V≠0:=by
  intro e
  have lhs:=mul_ne_zero (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz)
  apply lhs
  rw[ident,e]
  simp[L]
 have vl:(L κ V).natDegree≤ V.natDegree:=by
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact (Polynomial.natDegree_hasseDeriv_le V 2).trans (Nat.sub_le _ _)
  ·have h:=natDegree_mul_le (p:=κ) (q:=V.derivative)
   have:=natDegree_derivative_le V
   omega
 have a:=(natDegree_add_le (Ndom*L κ V) (Ndom.derivative*V.derivative)).trans
  (max_le_max (natDegree_mul_le.trans (Nat.add_le_add (Nat.le_refl _) vl))
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_derivative_le Ndom)
    (natDegree_derivative_le V))))
 rw[←ident,natDegree_mul (pow_ne_zero 4 ndomN) (mul_ne_zero (pow_ne_zero 2 pn) nz),
  natDegree_mul (pow_ne_zero 2 pn) nz,natDegree_pow,natDegree_pow,locator_degree] at a
 change p*V=R at eq
 rw[←eq,natDegree_mul pn vn]
 omega
theorem compressed50 {w:K[X]} (fl: ∀ i,(a.p i).derivative=0)
  (e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w)
  (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (u:K[X]) (hl:f.H*u=Ndom)
  (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative)
  (c:ℕ) (cc: ∀i j,(a.M i j).natDegree≤ c)
  (nz:L κ ((a.g*a.χ)^2*a.e^3*u*w)≠0):
  3*2097152+3*ht a.p+(L κ ((a.g*a.χ)^2*a.e^3*u*w)).natDegree ≤
  6*a.g.natDegree+3*a.e.natDegree+4*u.natDegree+3*a.χ.natDegree+
   max (2*a.g.natDegree+a.χ.natDegree+c) (f.H.natDegree+ht a.d+ht b.A):=by
 obtain ⟨i,ni,hi⟩:=a.pp.live
 obtain ⟨n,dn⟩:=s i
 have eq:a.p i*(Ndom^3*((a.p i)^2*((a.g*a.χ)^2*a.e^3*u*w))+(a.e*u*n)^4)=
   a.g^6*a.e^3*u^4*a.χ^3*(a.g^2*a.χ*a.M i i+f.H*a.d i*b.A i):=by
  have t:=e i i
  unfold err Δ at t
  rw[←hl,show (a.e*u*n)^4=(a.e*u)^4*(n^2)^2 by ring,←dn]
  linear_combination -(a.g*a.χ)^2*a.e^3*u^4*t+
   a.p i*(a.e*u)^4*(a.g*a.χ*b.A i)^2*CharTwo.two_eq_zero (R:=K[X])
 rw[←hi]
 apply (compression _ _ _ _ _ ni (fl i) kd mh eq nz).trans
 apply natDegree_mul_le.trans
 apply Nat.add_le_add
 ·have h:=natDegree_mul_le (p:=a.g^6*a.e^3*u^4) (q:=a.χ^3)
  have h':=natDegree_mul_le (p:=a.g^6*a.e^3) (q:=u^4)
  have h'':=natDegree_mul_le (p:=a.g^6) (q:=a.e^3)
  simp only[natDegree_pow] at h h' h''
  omega
 ·apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·apply natDegree_mul_le.trans
   apply Nat.add_le_add _ (cc i i)
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
  ·exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add_left (at_le _ _) _)) (at_le _ _))
end Project
end Duo47
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)
namespace Project
variable {a} {l:a.Link} (b:a.Project l)
variable {k den mid:ℕ} (p:f.Bands k den mid)
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
theorem dues67 (hard:f.Hard) (bn:∀z∈S,f.b z≠0) (hs:100000000≤S.card):
   ∃ A:Finset L₀,Rank3.Marked67 ι₀ f.H a.g a.e A ∧
    2210*a.e.natDegree+2496*p.r.l.natDegree≤312258000+1210*(A.card+ht a.d+k):=by
 obtain ⟨_,_,_,costs⟩:=hard
 have card:=a.t.card
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<a.t.I₀.card by omega)
 have mem:=a.t.sub hz
 obtain ⟨h,ha,hb,_⟩:=a.factored z hz
 obtain ⟨_,D,s,fa,fb,_,hh,cap,_⟩:=costs z mem
 have az:=f.an z mem
 have bz:=bn z mem
 rw[ha] at az
 rw[hb] at bz
 have pn:=right_ne_zero_of_mul az
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul az)
 have rn:=right_ne_zero_of_mul bz
 have dx:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,zc47_deg])
 let P:=h*atx a.p (zc47 q z)
 have pN:P≠0:=mul_ne_zero hn pn
 have ae:f.a z=a.e*P:=by rw[ha];unfold P;ring
 have be:D.gj 1≠0:=by rw[←fb,hb];exact mul_ne_zero f.hn bz
 obtain ⟨A,good,pay⟩:=markCount67 s a.en a.gn pN rn p.r.hl hh (fa.symm.trans ae)
    ⟨h,dvd_mul_right _ _,by rw[←fb,hb,mul_assoc f.H]⟩ be
 refine ⟨A,good,?_⟩
 have low:=congrArg natDegree hh
 rw[loc_deg,nativeHighSites_card] at low
 have size:=D.n_sum_eq_N
 norm_num[N] at size
 have hn0:=congrArg natDegree p.r.hl
 have ln:=right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
 rw[natDegree_mul f.hn ln,locator_degree] at hn0
 have price:=cap.2.2.2.1
 have deg:=p.ad z mem
 have cost:=(degABC D).1
 rw[←fa,ae,natDegree_mul a.en pN] at cost
 rw[ae,natDegree_mul a.en pN] at deg
 omega

theorem price_end (hq:q=1∨q=2) (hs:100000000≤ S.card)
  (bn: ∀z∈S,f.b z≠0) (pick:(4*k+p.r.l.natDegree≤1048577+den∨7*k≤1420300+3*den)∧
    4*k+p.r.l.natDegree≤1057644+den∧k+p.r.l.natDegree≤367050)
  (paid:ℕ) (dues:2210*a.e.natDegree+2496*p.r.l.natDegree≤312258000+1210*(paid+ht a.d+k))
  (flat: ∀ i,(a.p i).derivative=0)
  {w:K[X]} (e: ∀i j,b.err i j=f.H^3*a.p j*(a.p i)^2*w) (wn:w≠0)
  (s: ∀i,∃n:K[X],a.g*a.χ*b.A i=n^2)
  (κ:K[X]) (kd:κ.natDegree≤0) (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative):
  (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)≠0 →
   (L κ ((a.g*a.χ)^2*a.e^3*p.r.l*w)).natDegree+w.natDegree <
    6*a.g.natDegree+a.e.natDegree+a.χ.natDegree+2*paid) ∧
  a.e.natDegree+p.r.l.natDegree+w.natDegree<2*(denominator a.e).natDegree+2*paid:=by
 have hc:=a.c_price p hq hs
 obtain ⟨ad,ps,wide,md⟩:=a.pp_cost p flat hq hs
 obtain ⟨bd,wide2⟩:=a.dd_cost p flat hq hs bn
 have hl:=congrArg natDegree p.r.hl
 have l0:p.r.l≠0:=right_ne_zero_of_mul
  (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)
 rw[natDegree_mul f.hn l0,locator_degree] at hl
 have ht:=p.r.ld
 have low:=p.ld
 obtain ⟨eq,le⟩:=band_values47 k den mid _ _ _ _ _ _ _ _ _ _ _ _ paid pick dues hl
  ad bd (by omega) ps wide wide2 a.den_le md (costL (l:=l) hc) a.χd
  (b.costA hc) (b.costW hc e wn)
 refine ⟨?_,le⟩
 intro nz
 have:=b.compressed50 flat e s p.r.l p.r.hl κ kd mh _ hc nz
 omega
end Project
variable {k den mid:ℕ} (p:f.Bands k den mid)
include a p in
theorem impossible (hq:q=1∨q=2) (hs:100000000≤ S.card) (wide:f.Wider)
  (bn: ∀z∈S,f.b z≠0) (hard:f.Hard) (pick:(4*k+p.r.l.natDegree≤1048577+den∨7*k≤1420300+3*den)∧
    4*k+p.r.l.natDegree≤1057644+den∧k+p.r.l.natDegree≤367050):False:=by
 obtain ⟨l⟩:=a.link
 by_cases flat:(a.p false*a.p true).derivative=0
 ·have fl:=a.flat_of flat
  obtain ⟨b⟩:=l.project
  obtain ⟨w,e⟩:=b.weave
  have small:=a.psmall fl wide hq hs p.ad p.wd pick.2.1
  obtain ⟨bound,denom,_,_⟩:=a.pp_cost p fl hq hs
  have h:=congrArg natDegree p.r.hl
  rw[natDegree_mul f.hn (right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)),locator_degree] at h
  have joint:a.e.natDegree+5*ht a.p+5237777≤3*f.H.natDegree:=by
   clear * - small bound denom pick h
   omega
  have s:=b.sqA small joint
  have wn:=b.nonzero hs e s
  obtain ⟨κ,kd,mh⟩:=locator_operator_coefficient
  obtain ⟨A,marks,dues⟩:=Project.dues67 (a:=a) p hard bn hs
  obtain ⟨cap,wd⟩:=b.price_end p hq hs bn pick A.card dues fl e wn s κ kd mh
  obtain ⟨y,dv⟩:=b.fourth_div fl e s p.r.l p.r.hl
  exact rank3_value47 f.H p.r.l a.g a.e w a.χ y κ marks p.r.hl a.gn a.en wn a.χn
    kd mh cap wd dv (b.sharedC e wn) (b.shared e wn) (b.odd e s wn)
 ·obtain ⟨b⟩:=l.tangent flat
  apply b.impossible hq hs hard bn
  have:=a.t.card
  obtain ⟨z,hz,hh⟩:=ht_point a.d hq (by omega:4≤a.t.I₀.card) true
  change ht a.d≤(atx a.d ((zc47 q z)^2)).natDegree at hh
  obtain ⟨m,_,he,_⟩:=a.factored z hz
  have n:=bn z (a.t.sub hz)
  have d:=p.bd z (a.t.sub hz)
  have an:=f.an z (a.t.sub hz)
  have ad:=p.ad z (a.t.sub hz)
  have wd:=p.wd z (a.t.sub hz)
  have adeg:(denominator (f.a z)).natDegree≤(f.a z).natDegree:=by
   simpa using (denom_add an (one_ne_zero:(1:K[X])≠0)
    (one_ne_zero:(1:K[X])≠0) derivative_one).1
  rw[he] at n d
  have hn:=left_ne_zero_of_mul n
  rw[natDegree_mul hn (right_ne_zero_of_mul n),natDegree_mul (left_ne_zero_of_mul hn) a.gn] at d
  have h:=congrArg natDegree p.r.hl
  rw[natDegree_mul f.hn (right_ne_zero_of_mul (show f.H*p.r.l≠0 by rw[p.r.hl];exact ndomN)),locator_degree] at h
  omega
end Duo47
end Family47
end
section
set_option maxHeartbeats 960000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
private theorem nontrivial {R T U V:K[X]} (hq:q=1∨q=2) (hs:4≤ S.card)
  (nz:U≠0∨V≠0∨R≠0∨T≠0)
  (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
  R≠0∨T≠0:=by
 by_contra! h
 have j (z:K) (hz:z∈S):
   0∣cubic47 (zc47 q z) U 0 V 0:=by
  have e:=rel z hz
  rw[ax47,h.1,h.2,mul_zero,add_zero,mul_zero] at e
  simpa [cubic47,bx47] using (mul_eq_zero.mp e).resolve_left (f.an z hz)
 obtain ⟨a,_,b,_⟩:=cubic47_dvd hq hs j
 simp at a b
 simp[a,b,h.1,h.2] at nz
private theorem lin_slope {R T U V:K[X]} (hq:q=1∨q=2) (hs:4≤ S.card)
  (nz:U≠0∨V≠0∨R≠0∨T≠0) (e:rs47 R T U 0 V=0)
  (rel:∀z∈S,f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T):
  ∃A B D:K[X],D≠0∧∀z∈S,ax47 (zc47 q z) R T≠0 →
    f.a z*(A+zc47 q z*B)=f.b z*D:=by
 have hn:=f.nontrivial hq hs nz rel
 unfold rs47 at e
 rw[mul_zero,sub_zero] at e
 by_cases n:T=0
 ·have nr:=hn.resolve_right (not_not.mpr n)
  have v:V=0:=by
   rw[n,zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
   exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ nr)
  exact ⟨U,0,R,nr,fun z hz _=> by simpa [v,n,bx47,ax47] using rel z hz⟩
 refine ⟨R*V,T*V,T^2,pow_ne_zero _ n,?_⟩
 intro z hz h
 have t:=rel z hz
 apply mul_left_cancel₀ h
 have d:R^2*V=T^2*U:=by
  linear_combination e-T^2*U*CharTwo.two_eq_zero (R:=K[X])
 unfold ax47 bx47 at *
 linear_combination T^2*t+f.a z*d+f.a z*R*zc47 q z*T*V*CharTwo.two_eq_zero (R:=K[X])
private theorem ax_lost {R T:K[X]} (hq:q=1∨q=2) (n:R≠0∨T≠0):
  (S.filter fun z=> ax47 (zc47 q z) R T=0).card≤1:=by
 apply Finset.card_le_one.mpr
 intro x hx y hy
 by_contra ne
 have d:(zc47 q x-zc47 q y)*T=0:=by
  have e:=(Finset.mem_filter.mp hx).2
  have h:=(Finset.mem_filter.mp hy).2
  unfold ax47 at e h
  linear_combination e-h
 have tz:=(mul_eq_zero.mp d).resolve_left (zc47_unit hq ne).ne_zero
 have r:=(Finset.mem_filter.mp hx).2
 rw[ax47,tz,mul_zero,add_zero] at r
 simp[tz,r] at n
theorem to_linear (hq:q=1∨q=2) (hs:100000001≤ S.card) (dep:f.Dependent):
  Nonempty (f.Duo47)∨∃ U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Linear:=by
 obtain ⟨U,V,R,T,nz,rel⟩:=dep
 have r (z:K) (hz:z∈S):
   f.a z*bx47 (zc47 q z) U 0 V=f.b z*ax47 (zc47 q z) R T:=by
  unfold bx47 ax47 zc47
  rw[mul_zero,add_zero,← pow_mul]
  exact rel z hz
 have n:=f.nontrivial hq (by omega) nz r
 by_cases e:rs47 R T U 0 V=0
 ·right
  obtain ⟨u,v,d,dn,s⟩:=f.lin_slope hq (by omega) nz e r
  let J:=S.filter fun z=> ¬ax47 (zc47 q z) R T=0
  have sub:J⊆S:=Finset.filter_subset _ _
  have c:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=> ax47 (zc47 q z) R T=0)
  have small:=ax_lost (S:=S) hq n
  refine ⟨J,sub,?_,u,v,d,dn,?_⟩
  ·unfold J;omega
  intro z hz
  exact s z (sub hz) (Finset.mem_filter.mp hz).2
 left
 have ac (z:K) (hz:z∈S):ax47 (zc47 q z) R T≠0:=by
  intro eq
  have h:=r z hz
  rw[eq,mul_zero] at h
  have t:=(mul_eq_zero.mp h).resolve_left (f.an z hz)
  exact e (by rw[rs47_ideal (zc47 q z),t,eq,mul_zero,zero_mul,add_zero])
 have pair:Pair47 f False R T U 0 V:=⟨ac,r,False.elim,fun _=>⟨rfl,e⟩⟩
 obtain ⟨t⟩:=pair.pack hq (by omega)
 exact t.duo hq (by omega)
end Family47
end
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
section
theorem sq_inj47 {a b:K[X]} (h:a^2=b^2):a=b:=by
 have z:(a+b)^2=0:=by rw[add_pow_char _ _ 2,h,CharTwo.add_self_eq_zero]
 exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp z)).trans (CharTwo.neg_eq _)
structure Cool (f:Twin S) where
 α:K[X]
 β:K[X]
 c:K[X]
 n:K[X]
 an:α≠0
 bn:β≠0
 cn:c≠0
 nn:n≠0
 hh:f.H=α^2
 jj:f.J=β^2
 cc:f.C0=c^2
 m2:n^2=f.m*f.E
 qh:f.Q*f.E=n*α^2
 gj:f.g*f.E=n*β^2
theorem cool (flat:f.C0.derivative=0):Nonempty (Cool f):=by
 obtain ⟨α,ha⟩:=(derivative_eq_zero_iff_sq _).mp f.Hflat
 obtain ⟨β,hb⟩:=(derivative_eq_zero_iff_sq _).mp f.jd
 obtain ⟨c,hc⟩:=(derivative_eq_zero_iff_sq _).mp flat
 obtain ⟨n,hn⟩:=(derivative_eq_zero_iff_sq _).mp (f.mflat flat)
 have a:α≠0:=by intro z;apply f.Hn;rw[ha,z,zero_pow (by decide:2≠0)]
 have b:β≠0:=by intro z;apply f.Jn;rw[hb,z,zero_pow (by decide:2≠0)]
 have d:c≠0:=by intro z;apply f.cn;rw[hc,z,zero_pow (by decide:2≠0)]
 have n0:n≠0:=by intro z;apply mul_ne_zero f.m0 f.en;rw[hn,z,zero_pow (by decide:2≠0)]
 refine ⟨⟨α,β,c,n,a,b,d,n0,ha,hb,hc,hn.symm,?_,?_⟩⟩
 ·rw[←ha]
  apply sq_inj47
  rw[mul_pow,mul_pow,←hn]
  linear_combination -f.E*f.mH flat
 ·rw[←hb]
  apply sq_inj47
  rw[mul_pow,mul_pow,←hn]
  linear_combination -f.E*f.mJ flat
namespace Cool
variable {f:Twin S} (p:Cool f)
include p
end Cool
end
end Twin
namespace Twin.Cool
variable {S:KerD45Syzygy D} {f:Twin S} (p:Cool f)
section
structure Link (p:Cool f) where
 w:K[X]
 r:K[X]
 wn:w≠0
 ws:w^2=p.n*f.E*f.Y
 wa:p.α*w=f.E*f.Δ*loc (low D)*loc (off S)*(f.B+delta S*loc (off S)*p.c)
 rs:f.r*loc (low D)*f.E=p.n*r^2
 mw:Ndom*w=p.n*loc (low D)*loc (off S)*(p.α*S.R+delta S*r)
namespace Link
variable {p:Cool f} (v:Link p)
noncomputable def G:=p.n*loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*v.w
end Link
end
end Twin.Cool
namespace Twin.Cool.Link
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} (v:Link p)
section
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
structure Bridge (v:Link p) where
 W:K[X]
 H:K[X]
 U:K[X]
 HH:H^2=(D.gj 2*(p.n*loc (low D))).derivative
 UU:U^2=(loc (off S)*W).derivative
 gw:v.G*v.w=delta S*(W+p.n*loc (low D)*f.E^2*loc (low D)*loc (off S)^2*f.Δ*p.c)
namespace Bridge
variable {v:Link p} (b:Bridge v)
end Bridge
end
end Twin.Cool.Link
section
theorem at4_dvd47 {F:Type*} [Field F] [IsAlgClosed F] (i:K →+* F)
  {A B:K[X]} (an:A≠0) (v: ∀ x:F,At4 i x B (v4 i x A)):A∣B:=by
 by_cases z:B=0
 ·rw[z];exact dvd_zero _
 apply (Polynomial.map_dvd_map' i).mp
 apply ((IsAlgClosed.splits _).dvd_iff_roots_le_roots (mapN i an) (mapN i z)).mpr
 rw[Multiset.le_iff_count]
 intro y
 rw[count_roots,count_roots]
 have h:=v y z
 unfold v4 mult at h
 omega
namespace Twin.Cool
variable {S:KerD45Syzygy D} {f:Twin S} (p:Cool f)
noncomputable def Uden:=
  C f.γ*D.gj 2*f.E*loc (low D)*loc (off S)*f.Δ*f.Z0+
  p.n*p.β^2*loc (low D)*loc (off S)^2*delta S*f.Δ*f.B
end Twin.Cool
end
namespace Twin.Cool.Link
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} (v:Link p)
namespace Bridge
variable {v:Link p} (b:Bridge v)
noncomputable def Fdual (θ:K[X]):=
  θ*f.E*b.H*v.w+p.n*p.β*delta S*b.U
end Bridge
end Twin.Cool.Link
namespace Twin
theorem core47_flat {F:Type*} [Field F] [CharP F 2] (a:F[X]):
  (core47 a).derivative=0:=by
 let g:=core47 a
 have ga:g∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 have gd:g∣a.derivative:=EuclideanDomain.gcd_dvd_right a a.derivative
 have eg:=congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
 simp only[derivative_add,derivative_mul,derivative_twice_zero,zero_mul,zero_add] at eg
 have dg:g∣g.derivative:=by
  change g∣(EuclideanDomain.gcd a a.derivative).derivative
  rw[eg]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left ga _))
   (dvd_mul_of_dvd_left gd _)
 by_cases h:g.natDegree=0
 ·exact derivative_of_natDegree_zero h
 by_contra nz
 exact ((Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz))
theorem core47_nonzero {F:Type*} [Field F] {a:F[X]} (an:a≠0):core47 a≠0:=by
 have d:core47 a∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 intro h;rw[h] at d;exact an (zero_dvd_iff.mp d)
theorem core47_square {F:Type*} [Field F] [CharP F 2] {a b c g:F[X]}
  (gs:g^2=core47 a) (dv:c^2∣a*b^2):c∣g*b:=by
 obtain ⟨r,h⟩:=dv
 have e:=congrArg derivative h
 rw[derivative_mul,derivative_square,mul_zero,add_zero,derivative_mul,
  derivative_square,zero_mul,zero_add] at e
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow,gs,core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,
   mul_right_comm a _ (b^2),mul_right_comm a.derivative _ (b^2),h,e]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
   (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
namespace Cool.Link.Bridge
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p} (b:Bridge v)
end Cool.Link.Bridge
end Twin
namespace Twin.Cool.Link.Bridge
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable (b:Bridge v)
structure Fuse (b:Bridge v) where
 θ:K
 g:K[X]
 h:K[X]
 D0:K[X]
 ht:(C θ)^2=C f.γ
 gs:g^2=core47 (D.gj 2)
 gn:g≠0
 lh:g*b.Fdual (C θ)=p.n*f.E*p.α*h
 norm:p.Uden=p.n*p.α^2*D0
namespace Fuse
variable {b:Bridge v} (z:Fuse b)
end Fuse
end Twin.Cool.Link.Bridge
namespace Twin.Cool
variable {S:KerD45Syzygy D} {f:Twin S} (p:Cool f)
theorem a4:p.α^4=C f.μ*D.gj 2*f.E+Ndom*p.β^4:=by
 have h:=f.Hsq
 rw[p.hh,p.jj,←pow_mul,←pow_mul] at h
 norm_num at h
 linear_combination -h-Ndom*p.β^4*CharTwo.two_eq_zero (R:=K[X])
theorem meb:Ndom*f.E*D.gj 1*loc (low D)^2=(Ndom*p.n)^2:=by
 rw[mul_pow,p.m2]
 linear_combination Ndom*f.E*f.mm
namespace Link
variable {p:Cool f} (v:Link p)
structure Root (v:Link p) where
 ρ:K[X]
 V:K[X]
 vn:V≠0
 pf:ph S=loc (highPlaneSites S)^3*ρ
 vw:v.w=p.n*V
 dv:(f.E*loc (low D)*loc (off S)*ρ).derivative=V^4
end Link
end Twin.Cool
namespace Twin.Cool.Link.Root
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable (s:Root v) (b:Bridge v)
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
noncomputable def lp (p:Cool f):=loc (low D)^2*f.E^3*loc (off S)^2*f.Δ*p.c
end
section
noncomputable def g1:=loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*s.V
structure Small (s:Root v) (b:Bridge v) where
 C1:K[X]
 Z1:K[X]
 cw:f.E*b.W=p.n*C1
 cq:s.V*f.E*v.G=delta S*(C1+lp p)
 gz:f.E*s.g1=f.Δ*Z1
 zd:Z1^2=(D.gj 2*f.E*loc (low D)*loc (off S)*C1).derivative
namespace Small
variable {s:Root v} {b:Bridge v} (h:Small s b)
end Small
end
end Twin.Cool.Link.Root
namespace Twin.Cool.Link.Root
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable (s:Root v)
section
noncomputable def F:=C f.μ*(f.E*loc (low D)*loc (off S)*s.ρ)
structure Jet (s:Root v) where
 ZZ:K[X]
 Rr:K[X]
 J:K[X]
 θ:K
 ht:(C θ)^2=C f.γ
 zs:ZZ^2=s.F+Ndom*s.V^4
 zd:ZZ.derivative=C f.μ*J^2
 zr:ZZ=Rr^2+Ndom*J^2
namespace Jet
variable {s:Root v} (j:Jet s)
end Jet
end
end Twin.Cool.Link.Root
namespace Twin.Cool.Link.Root.Jet
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable {s:Root v} (j:Jet s)
structure Low (j:Jet s) where
 m:K[X]
 m0:K[X]
 u:K[X]
 t:K[X]
 y:K[X]
 mm:Ndom=m0+m^4
 md:m.derivative.natDegree≤0
 m0d:m0.natDegree<4
 al:p.α=u+m*p.β
 rt:j.Rr=t+m*s.V+m^2*j.J
 qy:p.α*j.J+p.β*s.V=f.Δ*y
namespace Low
variable {j:Jet s} (r:Low j)
end Low
end Twin.Cool.Link.Root.Jet
namespace Twin.Cool.Link.Root
variable {S:KerD45Syzygy D} {f:Twin S} {p:Cool f} {v:Link p}
variable (s:Root v)
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
end
section
end
end Twin.Cool.Link.Root
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthShiftRatio47
end Batch68GroupOfFourthShiftRatio47
