import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option linter.all false



set_option Elab.async false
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
  (small:9589*t+12849*l+1114*s≤3128010000+10611*v)
  (unpaid:1000000*t+1208279*l-1107703*v-74453*τ+33295*(s-v)<289252000000):False:=by
 rcases cap with ⟨_,l0,v0,_,_,_,hi,_,syz,raw⟩
 linarith only [l0,v0,hi,syz,raw,cd,bound,small,unpaid]

theorem endContradiction65 (i:K →+* F)
    (small:9589*cost D+12849*(D.n0+D.n1)+1114*(tags47 D).card≤3128010000+10611*D.n3)
    (unpaid:1000000*(cost D:ℤ)+1208279*((D.n0:ℤ)+D.n1)-1107703*D.n3-
      74453*((denominator (D.gj 2)).natDegree:ℤ)+33295*(((tags47 D).card:ℤ)-D.n3)<289252000000)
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
  (cap: ∀ i,d.D.k i≤3) (charge:B6407LabelAlphabet.charge f<252000):
  (tags47 d.D).card≤251999:=by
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
  (sh:cost D+2*(D.n0+D.n1)<508141)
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
  (sh:cost D+2*(D.n0+D.n1)<508141)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0):
  OpSite S κ=0:=by
 unfold OpSite
 rw[mid,zero_mul,zero_add,←mul_assoc,mul_comm (Ndom*D.gj 0),
  op_mul_flat _ _ _ _ (derivative_square _) (by rw[hasse2_square,derivative_comp_square];simp),
  middle_zero_op D κ mid sh mh kd,mul_zero]
theorem op_zero_p0 (cross:ShortCross64 D) (S:KerD45Syzygy D) (p0:S.P0=0) (κ:K[X])
  (sh:1000*cost D+1289*(D.n0+D.n1)≤311701000+1210*D.n3)
  (sh63:1000*cost D+1276*(D.n0+D.n1)≤312004000+1186*D.n3)
  (plane:cost D+2*(D.n0+D.n1)<508141) (small:2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1)→952*cost D+1268*(D.n0+D.n1)+86*(tags47 D).card≤305608000+1095*D.n3)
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
theorem Twin.deriv_zero {S:KerD45Syzygy D} (f:Twin S) (small:9589*cost D+12849*(D.n0+D.n1)+1114*(tags47 D).card≤3128010000+10611*D.n3)
  (unpaid:1000000*(cost D:ℤ)+1208279*((D.n0:ℤ)+D.n1)-1107703*D.n3-
      74453*((denominator (D.gj 2)).natDegree:ℤ)+33295*(((tags47 D).card:ℤ)-D.n3)<289252000000):
  f.C0.derivative=0:=by
 by_contra nz
 exact f.endContradiction65 (algebraMap K (AlgebraicClosure K)) small unpaid nz
theorem form47 (D:KerD45Data) (cross:ShortCross64 D)
  (sh:1000*cost D+1289*(D.n0+D.n1)≤311701000+1210*D.n3)
  (sh63:1000*cost D+1276*(D.n0+D.n1)≤312004000+1186*D.n3)
  (plane:cost D+2*(D.n0+D.n1)<508141) (small:2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1)→952*cost D+1268*(D.n0+D.n1)+86*(tags47 D).card≤305608000+1095*D.n3):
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
  (charge:B6407LabelAlphabet.charge f<252000)
  (short:1000*(f.WF-5242874)+1289*(2*count f.k 0+count f.k 1)≤311701000+1210*count f.k 3)
  (short63:1000*(f.WF-5242874)+1276*(2*count f.k 0+count f.k 1)≤312004000+1186*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤508140)
  (save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   952*(f.WF-5242874)+1268*(count f.k 0+count f.k 1)+86*(exceptionalCount f+count f.k 3)≤305608000+1095*count f.k 3)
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
