import ProximityPrize.SubmissionBinaryLower.Z43Native
import ProximityPrize.SubmissionBinaryLower.ZTilt64

set_option Elab.async false
set_option autoImplicit false
section
namespace ProximityPrize.SubmissionBinaryLower.B6445CleanLow64
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
/-! ### Plan Constants, `64.64` P64 Allowance Receipt, and Moment Receipts -/
def sourceMoments6430R53:Fin 8→ℕ:= ![19155344,91136339467,4025017155,95563259481924730,542160104954817035435,34064964756441263430,32486921279035,5817157610005]
private theorem srcPrefix1759:
  affineMoments 1048575 2890 6626 2891 = ![4180386,8054210360,0,8445439601131820,18307601695353502805,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem srcPrefix6445:
  affineMoments 1048575 2890 6626 6627 = ![14979294,59440815012,0,62328132972379920,287879191946131860945,0,0,0]:=by
 apply extendPairReceipt 1048575 2890 6626 2891 1868 0 2890 0 2891 0 0 (by decide) _ _ srcPrefix1759
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem source6430_receiptR53:
  affineMoments 1048575 2890 6626 9517=sourceMoments6430R53:=by
 apply extendPairReceipt 1048575 2890 6626 6627 1445 1 2889 2 2889 2 (-2) (by decide) _ _ srcPrefix6445
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
def cofactorMoments6430R53:Fin 8→ℕ:= ![19137159,91001976885,4020841105,95422370273345439,541069877930741415765,34010648866644182850,32435121549055,5809111751745]
private theorem cofPrefix1758:
  affineMoments 1048575 2889 6622 2890 = ![4177495,8045855370,0,8436678771670065,18282282898209030855,0,0,0]:=
 earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cofPrefix6440:
  affineMoments 1048575 2889 6622 6622 = ![14961109,59327332680,0,62209138267768329,287121206723165610495,0,0,0]:=by
 apply extendPairReceipt 1048575 2889 6622 2890 1866 0 2889 0 2890 0 0 (by decide) _ _ cofPrefix1758
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cofPrefix6441:
  affineMoments 1048575 2889 6622 6623 = ![14963998,59346463638,0,62229198507881463,287254045633194783843,0,0,0]:=by
 rw[show (6623:ℕ)=6622+1 by decide,momentsNext,cofPrefix6440]
 decide +kernel
private theorem cofPrefix8197:
  affineMoments 1048575 2889 6622 9511 = ![19137158,91001967374,4020838216,95422360300351503,541069783077596090469,34010620054664701746,32435094071776,5809103405424]:=by
 apply extendPairReceipt 1048575 2889 6622 6623 1444 1 2889 2 2887 2 (-2) (by decide) _ _ cofPrefix6441
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj
  constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem cofactor6430_receiptR53:
  affineMoments 1048575 2889 6622 9512=cofactorMoments6430R53:=by
 rw[show (9512:ℕ)=9511+1 by decide,momentsNext,cofPrefix8197]
 decide +kernel
theorem exterior_corners6430R53 (t n₀ n₁ v E z r B:ℤ)
  (h₀:0≤n₀) (h₁:0≤n₁) (hv:0≤v) (hE:0≤E) (hr:0≤r) (hb:0≤B)
  (upper:t≤402126) (hzt:z≤t) (supply:z≤r+n₀+v+E+n₁+B)
  (band:5*t+16*n₀+33*n₁+16*(8*t+12*n₀+7*n₁-2097176)≤4194304+156*v ∧ 12*t+20*n₀+21*(n₁+(8*t+12*n₀+7*n₁-2097176))≤8388608+128*v ∧ (2*n₁+2*E+16*v+4*B≤(8*t+12*n₀+7*n₁-2097176) ∨ 93*n₁+32*(2*E+16*v+4*B)≤35*(8*t+12*n₀+7*n₁-2097176)))
  (cost:2097176+16*v+E+4*B≤8*t+12*n₀+7*n₁):
  0 < -5694962954257593886237+21739221013080834*t+37335548579870144*n₀+18324100279815908*n₁-22268880044171580*v-214137720735988*E-4743851884063845*z+4739789726728430*r ∧
  0 < -5696034230734176982843+21739220305005951*t+37335890952820996*n₀+18324443271993654*n₁-22267900740867390*v-213885414013492*E-4744000655184730*z+4736662630414600*r ∧
  0 < -5696480574451758585188+21739071533885066*t+37336228720097096*n₀+18324781039269754*n₁-22267900740867390*v-213568660620992*E-4743702958429110*z+4736216085388100*r ∧
  0 < -11389925903502234978438+43478442007024509*t+74671097126873792*n₀+36648200543501182*n₁-44537760068739600*v-428275441283336*E-9487703763951640*z+9479579449283700*r ∧
  0 < -11392068456455401171650+43478440590874743*t+74671781872775496*n₀+36648886527856674*n₁-44535801462131220*v-427770827838344*E-9488001306193410*z+9473325256656040*r ∧
  0 < -11392961143890564376340+43478143048632973*t+74672457407327696*n₀+36649562062408874*n₁-44535801462131220*v-427137321053344*E-9487405912682170*z+9472432166603040*r :=by
 rcases band with ⟨room,space,j1|j2⟩<;>refine ⟨?_,?_,?_,?_,?_,?_⟩<;>linarith
abbrev plan6430:Plan:=⟨3212,2890,1093,6626,0,1135973845,0,0,68,0⟩
def jetcap1Witness (q:ℕ):CapWitness:=
 ⟨true,407,8250811133,150,288,428917,4198233310,(if q=1 then 12446947291 else 22795863386),0,0⟩
def cornerH6430 (q:ℕ) (c:Fin 3):ℕ:= ![5*q,42*q,42*q] c
def cornerS6430 (q:ℕ) (c:Fin 3):ℕ:= ![0,0,37*q] c
private theorem loc_2118_2889:
  rankKerD 2118 2889=8068751509∧localMoment 2118 2889=21035356361097:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2119_2889:
  rankKerD 2119 2889=8077119440∧localMoment 2119 2889=21061925626950:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2119_2890:
  rankKerD 2119 2890=8079365580∧localMoment 2119 2890=21071588521230:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2185_2889:
  rankKerD 2185 2889=8640525690∧localMoment 2185 2889=22867280201655:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_2187_2890:
  rankKerD 2187 2890=8660334834∧localMoment 2187 2890=22934000990943:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3209_2889:
  rankKerD 3209 2889=20386867290∧localMoment 3209 2889=66570107789095:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3210_2889:
  rankKerD 3210 2889=20401243275∧localMoment 3210 2889=66629640807010:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc_3212_2890:
  rankKerD 3212 2890=20435224663∧localMoment 3212 2890=66774938207642:=
 B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)
def primaryCoeff6430 (c:Fin 6):ℤ × ℤ × ℤ:=
 ![(2246140,8077119440,-9662894280),
  (10614071,8068751509,-36232160133),
  (10614071,8068751509,-36232160133),
  (33981388,20401243275,-145297400632),
  (19809144,8640525690,-66720789288),
  (48357373,20386867290,-204830418547)] c
def regularUnits6430:Fin 6→ℤ:= ![0,0,0,4574205,0,0]
def tailColumns6430:Fin 6→ℤ:= ![0,0,0,0,201144,0]
def tailSpectral6430:Fin 6→ℤ:= ![0,0,0,0,1955031756,0]
def exteriorUnits6430:ℕ:=24190745
theorem exteriorUnits_eq6430:
  (∑ i:Fin 1445,(plan6430.J+3*plan6430.s+2*i.val+1))=exteriorUnits6430:=by
 have total (a:ℕ):(∑ i:Fin 1445,(a+2*i.val+1))=1445*(a+1)+2*(1445*1444/2):=by
  have eq (i:Fin 1445):a+2*i.val+1=(a+1)+2*i.val:=by omega
  simp only[eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
  rw[Finset.sum_fin_eq_sum_range]
  have cutEq:(∑ i∈Finset.range 1445,if h:i<1445 then (⟨i,h⟩:Fin 1445).val else 0) =
    ∑ i∈Finset.range 1445,i:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp[Finset.mem_range.mp hi]
  rw[cutEq,Finset.sum_range_id]
  omega
 rw[total]
 decide
private theorem sum_range_quad6430 (n:ℕ) (a b c:ℤ):
  6*(∑ i∈Finset.range n,(a+b*(i:ℤ)+c*(i:ℤ)*(i:ℤ))) =
   6*(n:ℤ)*a+3*(n:ℤ)*((n:ℤ)-1)*b +
    (n:ℤ)*((n:ℤ)-1)*(2*(n:ℤ)-1)*c:=by
 induction n with
 | zero=> simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
private theorem tailBill_linear6430 (s J T H depth d:ℕ):
  tailBillZ50 s J T H depth d =
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*d))*((T:ℤ)+1) +
   (∑ i∈Finset.range depth,(((s:ℤ)+2*i+1)*(d*i+J+5*i+1)))*(H:ℤ):=by
 unfold tailBillZ50
 rw[Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 ring
private theorem tail_col_395:
  (∑ i∈Finset.range 68,(((((2890:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ))))=201144:=by
 have h:=sum_range_quad6430 68 2891 2 0
 have eq:(∑ i∈Finset.range 68,(((((2890:ℕ):ℤ)+2*i+1)*((1:ℕ):ℤ)))) =
   ∑ i∈Finset.range 68,((2891:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;ring
 rw[eq]
 generalize (∑ i∈Finset.range 68,((2891:ℤ)+2*(i:ℤ)+0*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
private theorem tail_spec_395:
  (∑ i∈Finset.range 68,
   (((((2890:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6626+2890:ℕ):ℤ)+5*i+1)))) =
   1955031756:=by
 have h:=sum_range_quad6430 68 27513647 36380 12
 have eq:(∑ i∈Finset.range 68,
   (((((2890:ℕ):ℤ)+2*i+1)*(((1:ℕ):ℤ)*i+((6626+2890:ℕ):ℤ)+5*i+1)))) =
   ∑ i∈Finset.range 68,((27513647:ℤ)+(36380:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)):=by
  apply Finset.sum_congr rfl;intro i _;push_cast;ring
 rw[eq]
 generalize (∑ i∈Finset.range 68,((27513647:ℤ)+(36380:ℤ)*(i:ℤ)+12*(i:ℤ)*(i:ℤ)))=v at h ⊢
 norm_num at h
 omega
def debtFormula6430 (q H:ℕ) (n:Fin 6→ℤ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 ∑ c,n c*((primaryCoeff6430 c).1*(T+1)+(primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q +
  regularUnits6430 c*(T+(plan6430.s:ℤ)*H+1) +
  tailColumns6430 c*(T+1)+tailSpectral6430 c*H)
theorem debt_formula_eq6430 (q H:ℕ) (n:Fin 6→ℕ):
  classDebtZ50 plan6430 q H n=debtFormula6430 q H (fun c=> n c):=by
 unfold classDebtZ50 debtFormula6430
 apply Finset.sum_congr rfl
 intro c _
 have hp:primaryDebt plan6430 q H c =
   (primaryCoeff6430 c).1*(q*plan6430.seed+1) +
   (primaryCoeff6430 c).2.1*H+(primaryCoeff6430 c).2.2*q:=by
  fin_cases c <;>
   norm_num[primaryDebt,primaryCoeff6430,plan6430,Plan.base,classOrder,classPrimary,classMiss,
    loc_2118_2889.1,loc_2118_2889.2,
    loc_2119_2889.1,loc_2119_2889.2,
    loc_2119_2890.1,loc_2119_2890.2,
    loc_2185_2889.1,loc_2185_2889.2,
    loc_2187_2890.1,loc_2187_2890.2,
    loc_3209_2889.1,loc_3209_2889.2,
    loc_3210_2889.1,loc_3210_2889.2,
    loc_3212_2890.1,loc_3212_2890.2] <;>
   ring
 have hr:regularDebt plan6430 q H c =
   regularUnits6430 c*(q*plan6430.seed+(plan6430.s:ℤ)*H+1):=by
  fin_cases c
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430,Plan.base,classPrimary,classMiss]
  ·simp[regularDebt,regularUnits6430]
  ·change (Fintype.card (B6402RegularSystem.Tests 3212 2890 1093 6626
    (q*1135973845+2890*H)):ℤ)=4574205*((q:ℤ)*1135973845+2890*H+1)
   rw[B6402RegularSystem.card_tests 3212 2890 1093 6626 _ (by decide) (by decide)]
   push_cast;ring
  ·simp[regularDebt,regularUnits6430]
  ·simp[regularDebt,regularUnits6430]
 have ht:tailDebtZ50 plan6430 q H c =
   tailColumns6430 c*(q*plan6430.seed+1)+tailSpectral6430 c*H:=by
  fin_cases c
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430,tailBillZ50]
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
  ·change tailBillZ50 2890 (6626+2890) (q*1135973845) H 68 1 =
    201144*((q:ℤ)*1135973845+1)+1955031756*H
   rw[tailBill_linear6430,tail_col_395,tail_spec_395]
   push_cast;ring
  ·simp[tailDebtZ50,tailColumns6430,tailSpectral6430]
 rw[hp,hr,ht]
 ring
def planWidth6430 (wf:ℤ) (n:Fin 6→ℤ):ℤ:=
 2*(2119*(A6430:ℤ)+(∑ c,n c*classMiss plan6430 c)+1093*n 5+
  0*(0+1048574-wf))-1
def rawMargin6430 (q H h:ℕ) (a:Profile):ℤ:=
 let W:=planWidth6430 a.wf a.counts
 let T:ℤ:=q*plan6430.seed
 momentFormula sourceMoments6430R53 W T q h a.tau 1 -
  momentFormula cofactorMoments6430R53 (W-a.wf) (T-H) q h a.tau 2 -
  2*debtFormula6430 q H a.counts
def exteriorDelta6430 (q H h:ℕ):ℤ:=
 let T:ℤ:=q*plan6430.seed
 2890*(exteriorSlope6412 sourceMoments6430R53 T q h -
     exteriorSlope6412 cofactorMoments6430R53 (T-H) q h) -
 2*(exteriorUnits6430:ℤ)*(T+(plan6430.s:ℤ)*H+1)
def exteriorRaw6430 (q H h:ℕ) (a:Profile) (r:ℤ):ℤ:=
 rawMargin6430 q H h a+exteriorDelta6430 q H h*r
def ExteriorLowerPass6430 (a:Profile) (r:ℤ):Prop:=
 let W:=planWidth6430 a.wf a.counts+2890*r
 1048575*((plan6430.J:ℤ)+plan6430.s)+a.tau*plan6430.s≤ W ∧
 1048575*((plan6430.J:ℤ)+plan6430.s-5)+a.tau*(plan6430.s-1)≤ W-a.wf ∧
 ∀ q:ℕ,q=1∨q=2 → ∀ c:Fin 3,
  0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r
theorem exterior_pass_of_direct_row (a:Profile) (r B:ℤ) (hb:0≤ B) (upper:a.wf≤5645000)
  (ht:0≤ a.wf-5242874) (hn0:0≤ a.n0) (hn1:0≤ a.n1) (hv:0≤ a.n3)
  (hE:0≤ a.e2) (_hf:0≤ a.e1) (hr:0≤ r) (hfle:a.e1≤ a.n1)
  (hZ:2097176+16*a.n3+a.e2+4*B≤8*(a.wf-5242874)+12*a.n0+7*a.n1)
  (hzt:a.tau≤ a.wf-5242874)
  (hzsup:a.tau≤ r+a.n0+a.n3+a.e2+a.e1+B)
  (hplane:(a.wf-5242874)+2*(a.n0+a.n1)≤502500)
  (hderiv:3*(a.wf-5242874)+4*(a.n0+a.n1)<1048576+2*a.n3)
  (band:5*(a.wf-5242874)+16*a.n0+33*a.n1+16*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)≤4194304+156*a.n3 ∧ 12*(a.wf-5242874)+20*a.n0+21*(a.n1+(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176))≤8388608+128*a.n3 ∧ (2*a.n1+2*a.e2+16*a.n3+4*B≤(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176) ∨ 93*a.n1+32*(2*a.e2+16*a.n3+4*B)≤35*(8*(a.wf-5242874)+12*a.n0+7*a.n1-2097176)))
  (hEv:a.e2+3*a.n3≤241200):
  ExteriorLowerPass6430 a r:=by
 set t:ℤ:=a.wf-5242874
 have hwf:a.wf=t+5242874:=by dsimp[t];ring
 have hWexp:planWidth6430 a.wf a.counts =
   10847205911-2186*(a.n0+a.n1)-2050*a.e2+0*(5481914-a.wf+2*a.n3):=by
  unfold planWidth6430 Profile.counts classMiss plan6430 A6430
  rw[Fin.sum_univ_six]
  simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
  ring
 refine ⟨?_, ?_, ?_⟩
 ·
  dsimp only
  rw[hWexp]
  change 1048575*((6626:ℤ)+2890)+a.tau*2890≤_
  rcases band with ⟨room,space,j1|j2⟩<;>linarith
 ·
  dsimp only
  rw[hWexp,hwf]
  change 1048575*((6626:ℤ)+2890-5)+a.tau*(2890-1)≤_
  rcases band with ⟨room,space,j1|j2⟩<;>linarith
 ·have all:=exterior_corners6430R53 t a.n0 a.n1 a.n3 a.e2 a.tau r B hn0 hn1 hv hE hr hb
   (by linarith only[hwf,upper]) hzt (by linarith only[hzsup,hfle]) band hZ
  obtain ⟨c0,c1,c2,c3,c4,c5⟩:=all
  intro q hq c
  rcases hq with rfl | rfl<;>fin_cases c
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r =
     -5694962954257593886237+21739221013080834*t+37335548579870144*a.n0+18324100279815908*a.n1-22268880044171580*a.n3-214137720735988*a.e2-4743851884063845*a.tau+4739789726728430*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 0) (cornerS6430 1 0) a r
   rw[hval];exact c0
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r =
     -5696034230734176982843+21739220305005951*t+37335890952820996*a.n0+18324443271993654*a.n1-22267900740867390*a.n3-213885414013492*a.e2-4744000655184730*a.tau+4736662630414600*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 1) (cornerS6430 1 1) a r
   rw[hval];exact c1
  ·have hval:exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r =
     -5696480574451758585188+21739071533885066*t+37336228720097096*a.n0+18324781039269754*a.n1-22267900740867390*a.n3-213568660620992*a.e2-4743702958429110*a.tau+4736216085388100*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 1 (cornerH6430 1 2) (cornerS6430 1 2) a r
   rw[hval];exact c2
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r =
     -11389925903502234978438+43478442007024509*t+74671097126873792*a.n0+36648200543501182*a.n1-44537760068739600*a.n3-428275441283336*a.e2-9487703763951640*a.tau+9479579449283700*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 0) (cornerS6430 2 0) a r
   rw[hval];exact c3
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r =
     -11392068456455401171650+43478440590874743*t+74671781872775496*a.n0+36648886527856674*a.n1-44535801462131220*a.n3-427770827838344*a.e2-9488001306193410*a.tau+9473325256656040*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 1) (cornerS6430 2 1) a r
   rw[hval];exact c4
  ·have hval:exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r =
     -11392961143890564376340+43478143048632973*t+74672457407327696*a.n0+36649562062408874*a.n1-44535801462131220*a.n3-427137321053344*a.e2-9487405912682170*a.tau+9472432166603040*r :=by
    unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412
     momentFormula debtFormula6430 cornerH6430 cornerS6430
    rw[hWexp,hwf,Fin.sum_univ_six]
    simp only[Profile.counts,primaryCoeff6430,regularUnits6430,tailColumns6430,
     tailSpectral6430,sourceMoments6430R53,cofactorMoments6430R53,exteriorUnits6430,
     Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Nat.cast_ofNat]
    ring
   change 0<exteriorRaw6430 2 (cornerH6430 2 2) (cornerS6430 2 2) a r
   rw[hval];exact c5
end ProximityPrize.SubmissionBinaryLower.B6445CleanLow64
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6445CleanLow64
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402LocalMoments
open B6402SeedCoordinates B6402PrimarySystem B6402MixedDegree B6402FibreSlice B6402ExceptionalSystem B6402ExceptionalSupport
open B6401FactorBound (G_val)
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407NativeLabelAssembly B6407NativePlace B6407ZeroMiddle B6407ZeroMiddleHybrid
open B6407GradedShear B6407MixedGradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (diagonalTop)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count same_counts)
open B6407TerminalResultant (planeMap planeValue)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open B6419ExteriorBreaker
open B6430StrongFourthGates (A6430)
open BetaKernel.Table.ZeroMiddle (tax exceptional finiteOnes finiteOnes_le)
open P64LineOrder P64Caps.Weighted
open B6445Fast49
open scoped Classical BigOperators
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] rankKerD localMoment
section
noncomputable def spatialCap6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 (2*(2119*(A6430:ℤ)+(∑ i,(missed plan6430 f i:ℤ))+
  1093*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1).toNat

private theorem spatial_formula64 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (hw:f.WF≤5645000):
 (spatialCap6430 f:ℤ)=
  2*(2119*(A6430:ℤ)+(∑ i,(missed plan6430 f i:ℤ))+
  1093*(three f).card+0*(0+1048574-(f.WF:ℤ)))-1:=by
 unfold spatialCap6430
 apply Int.toNat_of_nonneg
 have h:0≤∑ i,(missed plan6430 f i:ℤ):=Finset.sum_nonneg (fun i _=> Int.natCast_nonneg _)
 unfold A6430
 omega
def NativeExteriorSurplus6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 let S:=plan6430.s
 let J:=plan6430.J
 let T:=q*plan6430.seed
 let H:=mixed q f.F
 let W:=spatialCap6430 f+2890*rho.natDegree
 let R:= ↥(regularSites f)
 let E:= ↥(exceptionalSites f)
 (∑ i,Fintype.card (Seeds (primary plan6430 f i) S q T)) +
  (∑ i:R,Fintype.card (B6402RegularSystem.Tests (primaryTest plan6430 f i.val) S (missed plan6430 f i.val) J (T+S*H))) +
  Fintype.card (ExceptionalRows49 E S (J+S) T H (fun e=> missed plan6430 f e.val)) +
  Fintype.card (ExteriorTests2 1445 J S (T+S*H) rho.natDegree) +
  Fintype.card (GradedSlots wY (W-f.WF) (S-1) q (T-H) (J-4) d.natDegree (seedDegree d)) <
 Fintype.card (GradedSlots wY W S q T J d.natDegree (seedDegree d)) +
  (∑ i,Fintype.card (Seeds (primary plan6430 f i-f.k i) (S-1) q (T-H))) +
  Fintype.card (ExceptionalColumns49 E S (J+S) T H (fun e=> missed plan6430 f e.val) (fun e=> tailDegree f e.val))
def NativeExteriorFactor6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (d:K[X][X]) (rho:K[X]):Prop:=
 ∀ u:Global K wY (spatialCap6430 f+2*1445*rho.natDegree) plan6430.s q (q*plan6430.seed),
  (changedOrdinate (shearRatio d) (source q (q*plan6430.seed) u)).natDegree≤ plan6430.J →
  exteriorTests2 f.F rho 1445 plan6430.J (q*plan6430.seed+plan6430.s*mixed q f.F) u=0 →
  spatialEmbed6411 (rho^(2*1445))∣resultant f.F (source q (q*plan6430.seed) u) 1 plan6430.s
private theorem exterior_positive6430 (q H h:ℕ) (hq:q=1∨q=2) (hi:H≤42*q)
  (room:h+5*q≤ H) (a:Profile) (r:ℤ)
  (positive: ∀ c:Fin 3,0<exteriorRaw6430 q (cornerH6430 q c) (cornerS6430 q c) a r):
  0<exteriorRaw6430 q H h a r:=by
 have p₀:0<exteriorRaw6430 q (5*q) 0 a r:=positive 0
 have p₁:0<exteriorRaw6430 q (42*q) 0 a r:=positive 1
 have p₂:0<exteriorRaw6430 q (42*q) (37*q) a r:=positive 2
 have debtLine:37*(q:ℤ)*debtFormula6430 q H a.counts =
   (42*(q:ℤ)-H)*debtFormula6430 q (5*q) a.counts +
   ((H:ℤ)-5*q-h)*debtFormula6430 q (42*q) a.counts +
   h*debtFormula6430 q (42*q) a.counts:=by
  unfold debtFormula6430
  push_cast
  simp only[Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _;ring
 have eq:37*(q:ℤ)*rawMargin6430 q H h a =
   (42*(q:ℤ)-H)*rawMargin6430 q (5*q) 0 a +
   ((H:ℤ)-5*q-h)*rawMargin6430 q (42*q) 0 a +
   h*rawMargin6430 q (42*q) (37*q) a:=by
  unfold rawMargin6430
  push_cast
  have lhs:=moments_line6430 sourceMoments6430R53 q H h (planWidth6430 a.wf a.counts)
   (q*plan6430.seed) a.tau 1 0
  have rhs:=moments_line6430 cofactorMoments6430R53 q H h (planWidth6430 a.wf a.counts-a.wf)
   (q*plan6430.seed) a.tau 2 1
  simp only[zero_mul,sub_zero,one_mul] at lhs rhs
  linear_combination lhs-rhs-2*debtLine
 have delta:37*(q:ℤ)*exteriorDelta6430 q H h =
   (42*(q:ℤ)-H)*exteriorDelta6430 q (5*q) 0 +
   ((H:ℤ)-5*q-h)*exteriorDelta6430 q (42*q) 0 +
   h*exteriorDelta6430 q (42*q) (37*q):=by
  unfold exteriorDelta6430 exteriorSlope6412
  push_cast;ring
 have eq':37*(q:ℤ)*exteriorRaw6430 q H h a r =
   (42*(q:ℤ)-H)*exteriorRaw6430 q (5*q) 0 a r +
   ((H:ℤ)-5*q-h)*exteriorRaw6430 q (42*q) 0 a r +
   h*exteriorRaw6430 q (42*q) (37*q) a r:=by
  unfold exteriorRaw6430
  linear_combination eq+r*delta
 have qp:0<q:=by omega
 have z₀:0≤42*(q:ℤ)-H:=by omega
 have z₁:0≤(H:ℤ)-5*q-h:=by omega
 have z₂:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have:=mul_pos e p₀;have:=mul_nonneg z₁ p₁.le;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_pos e p₁;have:=mul_nonneg z₂ p₂.le;omega
 ·have:=mul_nonneg z₀ p₀.le;have:=mul_nonneg z₁ p₁.le;have:=mul_pos e p₂;omega
private theorem width_native6430 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (cap: ∀ i,f.k i≤3) (hi:f.WF≤5645000):
  (spatialCap6430 f:ℤ)=planWidth6430 (f.WF:ℤ) (fun c=> classCount f c):=by
 have hm:(∑ i,(missed plan6430 f i:ℤ))=∑ c,(classCount f c:ℤ)*classMiss plan6430 c:=by
  rw[←sum_class f (fun c=>(classMiss plan6430 c:ℤ))]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun x:ℕ=>(x:ℤ)) (classify_site plan6430 f i (cap i)).2.1.symm
 rw[spatial_formula64 f hi,hm,planWidth6430,(class_counts f cap).2.2.2.2.2]
 rfl
theorem surplus_of_exterior_pass6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (height:mixed q f.F≤42*q)
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (cap: ∀ i,f.k i≤3) (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (rho:K[X]) (hi:f.WF≤5645000) (pass:ExteriorLowerPass6430 (nativeProfile native d.natDegree) rho.natDegree):
  NativeExteriorSurplus6430 f d rho:=by
 let p:=plan6430
 let H:=mixed q f.F
 let h:=seedDegree d
 let tau:=d.natDegree
 let r:=rho.natDegree
 let W:=spatialCap6430 f+2890*r
 let T:=q*p.seed
 let a:=nativeProfile native tau
 have wEq:(W:ℤ)=planWidth6430 a.wf a.counts+2890*(r:ℤ):=by
  dsimp only[W]
  push_cast
  rw[← counts_native6430 native cap tau,width_native6430 f cap hi]
  simp only[a,nativeProfile,native.weight]
 have aW:a.wf=(f.WF:ℤ):=by simp only[a,nativeProfile,native.weight]
 have aT:a.tau=(tau:ℤ):=rfl
 have hrooms:f.WF≤ W∧1048575*(p.J+p.s)+tau*p.s≤ W ∧
   1048575*(p.J-4+(p.s-1))+tau*(p.s-1)≤ W-f.WF:=by
  have sr:=pass.1
  have cr:=pass.2.1
  rw[← wEq,aT] at sr
  rw[← wEq,aW,aT] at cr
  dsimp only[p,plan6430] at sr cr ⊢
  omega
 obtain ⟨wle,sr,cr⟩:=hrooms
 have hshape:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hseedRooms:H≤ T∧q*(p.J+p.s)+h*p.s≤ T+1 ∧
   q*(p.J-4+(p.s-1))+h*(p.s-1)≤ T-H+1:=by
  dsimp only[T,p,plan6430,H,h] at *
  rcases hq with rfl | rfl<;>omega
 obtain ⟨hT,ss,cs⟩:=hseedRooms
 have pos:=exterior_positive6430 q H h hq height hshape a r (pass.2.2 q hq)
 have src:=(rectangle_bounds 1048575 W p.s q T p.J tau h (by decide) sr ss).1
 have cof:=(rectangle_bounds 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h (by decide) cr cs).2
 have hsrcEq:rectangleDimension 1048575 W p.s q T p.J tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1:=by
  change rectangleDimension 1048575 W 2890 q (q*1135973845) 6626 tau h 1 =
   momentFormula sourceMoments6430R53 W ((q:ℤ)*1135973845) q h tau 1
  have ht:((q*1135973845:ℕ):ℤ)=(q:ℤ)*1135973845:=by push_cast;rfl
  rw[← ht]
  exact (rectangle_moment_formula 1048575 W 2890 q (q*1135973845) 6626 tau h 1 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m W (q*1135973845:ℕ) q h tau 1) source6430_receiptR53)
 have hcofEq:rectangleDimension 1048575 (W-f.WF) (p.s-1) q (T-H) (p.J-4) tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2:=by
  change rectangleDimension 1048575 (W-f.WF) 2889 q (q*1135973845-H) 6622 tau h 2 =
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*1135973845-H) q h tau 2
  have ht:((q*1135973845-H:ℕ):ℤ)=(q:ℤ)*1135973845-H:=by
   rw[Nat.cast_sub hT,Nat.cast_mul,Nat.cast_ofNat]
  rw[← Nat.cast_sub wle,← ht]
  exact (rectangle_moment_formula 1048575 (W-f.WF) 2889 q (q*1135973845-H) 6622 tau h 2 (by decide) (by decide)).trans
   (congrArg (fun m=> momentFormula m (W-f.WF:ℕ) (q*1135973845-H:ℕ) q h tau 2) cofactor6430_receiptR53)
 rw[hsrcEq] at src
 rw[hcofEq] at cof
 have hprim: ∀ i:I,primary p f i≤11000:=by
  intro i;have hi0:=cap i;unfold B6407ZeroMiddleHybrid.primary missed;dsimp only[p,plan6430,Plan.base];interval_cases e0:f.k i<;>split_ifs<;>decide
 have debt:=native_debt_leZ50 p f cap H hT (by decide)
  (fun i=> by have:=hprim i;dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
  (fun i=> by have:=hprim i;have:=Nat.sub_le (primary p f i) (f.k i);dsimp only[p,plan6430] at *;rcases hq with rfl | rfl<;>omega)
 have de:classDebtZ50 p q H (classCount f)≤ debtFormula6430 q H a.counts:=
  le_of_eq ((debt_formula_eq6430 q H (classCount f)).trans
   (congrArg (debtFormula6430 q H) (counts_native6430 native cap tau)))
 have debt':=le_trans debt de
 let extRows:=Fintype.card (ExteriorTests2 1445 p.J p.s (T+p.s*H) r)
 have eRows:(extRows:ℤ)=(exteriorUnits6430:ℤ)*((q:ℤ)*p.seed+(p.s:ℤ)*H+1)*r:=by
  dsimp only[extRows,T,p]
  rw[exteriorTests2_card,exteriorUnits_eq6430]
  push_cast;rfl
 have hwfEq:momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ)=exteriorRaw6430 q H h a r:=by
  unfold exteriorRaw6430 rawMargin6430 exteriorDelta6430 exteriorSlope6412 momentFormula
  rw[wEq,← aW,← aT,eRows]
  ring
 have hpos':0 < momentFormula sourceMoments6430R53 W ((q:ℤ)*p.seed) q h tau 1 -
   momentFormula cofactorMoments6430R53 ((W:ℤ)-f.WF) ((q:ℤ)*p.seed-H) q h tau 2 -
   2*debtFormula6430 q H a.counts-2*(extRows:ℤ):=hwfEq.symm ▸ pos
 dsimp only[NativeExteriorSurplus6430]
 rw[gradedCount_card wY (spatialCap6430 f+2890*rho.natDegree-f.WF) (plan6430.s-1) q
   (q*plan6430.seed-mixed q f.F) (plan6430.J-4) d.natDegree (seedDegree d) (by decide:1<wY),
  gradedCount_card wY (spatialCap6430 f+2890*rho.natDegree) plan6430.s q
   (q*plan6430.seed) plan6430.J d.natDegree (seedDegree d) (by decide:1<wY)]
 dsimp only[p,T,H,h,tau,r,W,extRows,plan6430] at src cof debt' hpos' ⊢
 dsimp only[wY]
 apply Int.ofNat_lt.mp
 simp only[Nat.cast_add]
 linarith only[src,cof,debt',hpos']
end
section
def JetCap1Certificate6430 (u₀ u₁:I→K) (q:ℕ) (S:Finset K) (P:K→K[X]) (Az:K→Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0∧Q.natDegree≤18186 ∧
  E.card≤2097152*(42*q)+1000000000*q ∧
  (∀ j a,((Q.coeff j).coeff a).natDegree≤1136095225*q) ∧
  weightedSupportDegree Q wY≤19338040779 ∧
  (∀ z∈S,z ∉ E→BCHKSSubstitutionVanish.triEval Q z (P z)=0) ∧
  (∀ z∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2119:ℤ)*((Az z).card-(A6430:ℤ))≤106844999)
private theorem band_tight_bounds (wf n0 n1 v E B:ℤ) (hn0:0≤n0) (hn1:0≤n1) (hv:0≤v) (hE:0≤E) (hB:0≤B)
  (hZ:2097176+16*v+E+4*B≤8*(wf-5242874)+12*n0+7*n1)
  (hband:5*(wf-5242874)+16*n0+33*n1+16*(8*(wf-5242874)+12*n0+7*n1-2097176)≤4194304+156*v ∧ 12*(wf-5242874)+20*n0+21*(n1+(8*(wf-5242874)+12*n0+7*n1-2097176))≤8388608+128*v ∧ (2*n1+2*E+16*v+4*B≤(8*(wf-5242874)+12*n0+7*n1-2097176) ∨ 93*n1+32*(2*E+16*v+4*B)≤35*(8*(wf-5242874)+12*n0+7*n1-2097176))):
  wf≤5551000∧v≤23000∧E≤95000:=by
 rcases hband with ⟨room,space,j1|j2⟩<;>refine ⟨?_,?_,?_⟩<;>linarith
private theorem final_price64 (w reg ex3 ex2 wf c lineSum ordSum gap:ℤ)
  (hwt:w+2186*reg ≤
    2*(2119*(A6430:ℤ)+1093*reg+68*ex2+1093*ex3)-1+2890*(wf-1048574)+0)
  (hord:(2*2119)*c+2*1093*ex3+2890*ordSum≤ lineSum)
  (charge:gap=wf-1048574-ordSum)
  (hg:gap≤32500) (he:ex2≤95000):
  w-lineSum+2*2119*(c-(A6430:ℤ))≤106844999:=by
 linarith only[hwt,hord,charge,hg,he]
private theorem missed_trim49 (a r u e:ℕ)
  (z:a=plan6430.b*r+plan6430.u*u+plan6430.v*e):a=1093*r+68*e:=by
 dsimp only[plan6430] at z
 simpa only [Nat.zero_mul,Nat.add_zero] using z
theorem exterior_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5645000)
  (height:mixed q f.F≤42*q) (kcap: ∀ i,f.k i≤3)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤502500)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤241200)
  (vCap:(three f).card≤80400)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (floor:∀ t∈S,(0:ℤ)*0≤(0:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈S,G_val f.WF f.k (Az t)<32501)
  {z:K} (d:NativeAt f z (P z) (Az z))
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (mzero:(f.F.coeff 1).coeff 2=0)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   5*((d.D.W_F:ℤ)-5242874)+16*(d.D.n0:ℤ)+33*(d.D.n1:ℤ)+16*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤4194304+156*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+128*(d.D.n3:ℤ) ∧ (2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∨ 93*(d.D.n1:ℤ)+32*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (rho:K[X]) (pn:rho≠0) (away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0)
  (supply:ExteriorLoss6430 d.D rho.natDegree)
  (bad:Finset K) (badCard:bad.card≤1000000000*q)
  (units: ∀ t∈S,t ∉ bad→IsCoprime rho (((evalZContact f.F t).coeff 1).eval (P t)))
  (jetFactor:NativeExteriorFactor6430 f den rho):
  JetCap1Certificate6430 u₀ u₁ q S P Az:=by
 have dcap: ∀ i,d.D.k i≤3:=fun i=> d.orders.symm ▸ kcap i
 obtain ⟨c0,c1,_,c3⟩:=same_counts d kcap
 have hExEq:B6407H16Total.exceptionalCount f=exceptional d.D:=B6407H16Total.exceptional_eq_native d
 have h3eq:(three f).card=count f.k 3:=rfl
 have hPlaneD:(d.D.W_F-5242874)+2*(d.D.n0+d.D.n1)≤502500:=by
  rw[d.weight,c0,c1];exact plane
 have hEvD:exceptional d.D+3*d.D.n3≤241200:=by
  rw[← hExEq,c3,← h3eq];exact evCap
 obtain ⟨B,_,countB,common⟩:=supply
 have hZ:=B6430ZeroMiddleDirect.zero_middle_exterior_row s mid dcap R T normal B common
 have hwD:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
 have taxB:tax d.D≤ rho.natDegree+d.D.n0+finiteOnes d.D+exceptional d.D+d.D.n3+B.card:=countB
 have hDegG2:(d.D.gj 2).natDegree≤ d.D.W_F-5242874:=by
  have h:=d.D.natDegree_gj_le 2
  have hw5:(2*((2:Fin 3):ℕ)+1)*wY=5242875:=by decide
  rw[hw5] at h
  have hsub:d.D.W_F+1-5242875=d.D.W_F-5242874:=Nat.succ_sub_succ d.D.W_F 5242874
  exact hsub ▸ h
 have hzt:tax d.D≤ d.D.W_F-5242874:=by
  have hden:(denominator (d.D.gj 2)).natDegree≤(d.D.gj 2).natDegree:=by
   obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (d.D.gj 2) d.D.g2_ne_zero
   have hdn:denominator (d.D.gj 2)≠0:=fun h=> d.D.g2_ne_zero (by simpa [h] using fact.symm)
   have hd:=congrArg Polynomial.natDegree fact
   rw[Polynomial.natDegree_mul gn hdn] at hd
   omega
  exact hden.trans hDegG2
 have hpass:ExteriorLowerPass6430 (nativeProfile d den.natDegree) rho.natDegree:=by
  apply exterior_pass_of_direct_row (nativeProfile d den.natDegree) rho.natDegree B.card
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile,d.weight];omega
  ·simp only[nativeProfile];rw[d.weight];omega
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact Int.natCast_nonneg _
  ·exact Int.natCast_nonneg _
  ·simp only[nativeProfile];exact_mod_cast finiteOnes_le d.D
  ·simp only[nativeProfile];omega
  ·simp only[nativeProfile,← stable];rw[d.weight] at hzt ⊢;omega
  ·simp only[nativeProfile,← stable];unfold exceptional finiteOnes at taxB;omega
  ·simp only[nativeProfile]
   have hw:5242874≤ d.D.W_F:=by rw[d.weight];exact wfLo
   have h1:((d.D.W_F-5242874:ℕ):ℤ)+2*((d.D.n0:ℤ)+d.D.n1)≤502500:=by
    exact_mod_cast hPlaneD
   rwa [Nat.cast_sub hw] at h1
  ·unfold B6407SmallGateOrdinary.DerivativeGate at deriv
   simp only[nativeProfile,d.weight,c0,c1]
   omega
  ·exact band B common
  ·simp only[nativeProfile];unfold exceptional at hEvD;exact_mod_cast hEvD
 have hsurp:=surplus_of_exterior_pass6430 hq f height d kcap den red rho wfHi hpass
 have hH:mixed q f.F≤ q*plan6430.seed:=
  height.trans (by simpa only [Nat.mul_comm 42 q] using Nat.mul_le_mul_left q (by decide:42≤ plan6430.seed))
 have hwf:wY-1≤ f.WF:=(by decide:wY-1≤5242874).trans wfLo
 obtain ⟨Q,Eold,qn,qd,lossOld,seed,wt,ord,capture⟩:=
  model_exterior_capture_gen plan6430 rfl (by decide) (by decide) (spatialCap6430 f) 1445
   f mzero den red hH hwf rho pn away jetFactor
   (by rw[show 2*1445=2890 by decide];exact hsurp)
 have qd':Q.natDegree≤18186:=qd.trans (by decide:plan6430.J+4*plan6430.s≤18186)
 let E:=Eold ∪ bad
 have hLoss:E.card≤2097152*(42*q)+1000000000*q:=
  (Finset.card_union_le Eold bad).trans
   (Nat.add_le_add (lossOld.trans (Nat.mul_le_mul_left 2097152 height)) badCard)
 have hSeed: ∀ j a,((Q.coeff j).coeff a).natDegree≤1136095225*q:=by
  intro j a
  have h2:q*plan6430.seed+plan6430.s*mixed q f.F≤1136095225*q:=by
   change q*1135973845+2890*mixed q f.F≤1136095225*q;omega
  exact (seed j a).trans h2
 have hEx2Eq:(ex2 f).card=B6407H16Total.exceptionalCount f:=by
  have same:nativeExceptionalTwoSites d.D=ex2 f:=(native_representative_marker_sites d).2
  rw[← same,nativeExceptionalTwoSites_fibre]
  exact (B6407H16Total.exceptional_eq_native d).symm
 have hms:(∑ i,missed plan6430 f i)=1093*(regular f).card+68*(ex2 f).card:=by
  exact missed_trim49 _ _ _ _ (missed_sum_r0 plan6430 rfl f kcap)
 have hbase3000:plan6430.base=2119:=by decide
 have hw1:wY-1=1048574:=by decide
 have htight:(f.WF:ℤ)≤5551000∧((three f).card:ℤ)≤23000∧((ex2 f).card:ℤ)≤95000:=by
  have hb:=band_tight_bounds d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D) B.card
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (by unfold exceptional finiteOnes at taxB;omega) (band B common)
  rw[d.weight] at hb
  have hEx2D:(ex2 f).card=B6407H16Total.nativeExceptional d.D:=by rw[hEx2Eq];exact hExEq
  rw[hEx2D,h3eq,←c3];exact hb
 have hwtZ:(weightedSupportDegree Q wY:ℤ)+2186*((regular f).card:ℤ) ≤
    2*(2119*(A6430:ℤ)+1093*((regular f).card:ℤ)+68*((ex2 f).card:ℤ)+
       1093*((three f).card:ℤ))-1+2890*((f.WF:ℤ)-1048574)+0:=by
  have hfl:1048574≤f.WF:=by omega
  rw[hw1] at wt
  have hs:=Int.ofNat_le.mpr wt
  push_cast [Nat.cast_sub hfl] at hs
  rw[spatial_formula64 f wfHi,←Nat.cast_sum,hms] at hs
  push_cast at hs
  linarith only[hs]
 have hWmax:weightedSupportDegree Q wY≤19338040779:=by
  unfold A6430 at hwtZ
  omega
 have hRoot: ∀ t∈S,t ∉ E→BCHKSSubstitutionVanish.triEval Q t (P t)=0:=by
  intro t ht he
  obtain ⟨b⟩:=native t ht
  have pd:(P t).natDegree≤ wY:=b.message ▸ b.D.hPdeg
  have eq:evalContact (evalZContact f.F t) (P t)=0:=by
   rw[← b.message,← b.contact]
   unfold B6407Table4Common.KerD45Data.F
   exact b.D.hFvan
  have fit (i:I):i∈Az t↔(P t).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval t:=by
   rw[eval_linePow,← b.fitSet,b.fullFits,b.message,b.received]
  exact capture t (fun h=> he (Finset.mem_union_left _ h)) (P t) (Az t) pd eq fit
   (units t ht (fun h=> he (Finset.mem_union_right _ h))) (load_tilt64 plan6430 rfl b kcap
     (agreement t ht) 0 (spatialCap6430 f) (floor t ht) (spatial_formula64 f wfHi))
 have hDef: ∀ t∈S,(weightedSupportDegree Q wY:ℤ) -
   (∑ i∈Az t,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(2119:ℤ)*((Az t).card-(A6430:ℤ))≤106844999:=by
  intro t ht
  obtain ⟨b⟩:=native t ht
  have hg:G_val f.WF f.k (Az t)≤32500:=by have:=gap t ht;omega
  have hcharge:=B6407BetaMarked.charge_identity b kcap
  have hord:=order_sum_zm plan6430 rfl rfl b kcap
   (fun i=> lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) ord
  have hE2le:((ex2 f).card:ℤ)≤95000:=htight.2.2
  change (2*(2119:ℤ))*((Az t).card:ℤ)+2*(1093:ℤ)*((three f).card:ℤ) +
   (2890:ℤ)*_≤_ at hord
  exact final_price64 _ _ _ _ _ _ _ _ _ hwtZ hord hcharge hg hE2le
 exact ⟨Q,E,qn,qd',hLoss,hSeed,hWmax,hRoot,hDef⟩
theorem native_jetcap1_certificate_6430 {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (wfLo:5242874≤ f.WF) (wfHi:f.WF≤5645000)
  (height:mixed q f.F≤42*q)
  (plane:(f.WF-5242874)+2*(count f.k 0+count f.k 1)≤502500)
  (deriv:B6407SmallGateOrdinary.DerivativeGate f)
  (evCap:B6407H16Total.exceptionalCount f+3*(three f).card≤241200)
  (vCap:(three f).card≤80400)
  (geom:B6407SmallGateOrdinary.Geometry f)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ t∈S,Nonempty (NativeAt f t (P t) (Az t)))
  (agreement: ∀ t∈S,A6430≤(Az t).card)
  (U:Finset K) (sub:U⊆S)
  (floor:∀ t∈U,(0:ℤ)*0≤(0:ℤ)*G_val f.WF f.k (Az t))
  (gap: ∀ t∈U,G_val f.WF f.k (Az t)<32501)
  {z:K} (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:KerD45Syzygy d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:FractionRing K[X])
  (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (band: ∀ outside:Finset (AlgebraicClosure K),
   (∀ x∈outside,(∀ i:I,B6407ExteriorNative.ι (BinaryIRSProfile.domain i)≠x) ∧
    ((d.D.gj 2).map B6407ExteriorNative.ι).eval x=0∧((d.D.gj 0).map B6407ExteriorNative.ι).eval x=0) →
   5*((d.D.W_F:ℤ)-5242874)+16*(d.D.n0:ℤ)+33*(d.D.n1:ℤ)+16*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤4194304+156*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+128*(d.D.n3:ℤ) ∧ (2*(d.D.n1:ℤ)+2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ)≤(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∨ 93*(d.D.n1:ℤ)+32*(2*((B6407H16Total.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)))
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den) (stable:tax d.D=den.natDegree)
  (large:1000000<S.card):
  JetCap1Certificate6430 u₀ u₁ q U P Az:=by
 let use (t:K) (ht:t∈S):NativeAt f t (P t) (Az t):=
  if eq:t=z then eq ▸ d else (native t ht).some
 have anchor:use z hz=d:=by simp[use]
 have low':LowRepresentative (use z hz):=anchor.symm ▸ low
 have mid':(use z hz).D.gj 1=0:=anchor.symm ▸ mid
 obtain ⟨z₁,h₁,sep⟩:=Finset.exists_mem_ne (s:=S) (by omega) z
 have big:2*(f.WF-5242874)<S.card:=by omega
 have many:mixed q f.F+(f.WF-5242874)/3<S.card:=by rcases hq with rfl | rfl<;>omega
 obtain ⟨rho,mon,degree,simple,countSup,points⟩:=
  native_exterior_family6430 hq S P Az use hz h₁ sep.symm low' geom clean mid' big many den red
 rw[anchor] at degree countSup points
 have mzero:=d.generic_middle_zero clean mid
 obtain ⟨bad,price,units⟩:=native_exterior_units6411 S P Az use z d mzero rho mon
  (fun x hx=> ⟨(points x hx).2.1,(points x hx).2.2.2.1⟩)
 have dmax:=d.D.natDegree_gj_le 2
 change (d.D.gj 2).natDegree≤ d.D.W_F+1-5242875 at dmax
 rw[d.weight] at dmax
 have dr:rho.natDegree≤402126:=by omega
 have cm:rho.natDegree*mixed q f.F≤402126*(42*q):=Nat.mul_le_mul dr height
 have reserve:402126*(42*q)≤1000000000*q:=by
  rw[← Nat.mul_assoc];exact Nat.mul_le_mul_right q (by decide)
 have away: ∀ i:I,rho.eval (BinaryIRSProfile.domain i)≠0:=by
  intro i zeros
  have mapped:(rho.map (algebraMap K (AlgebraicClosure K))).eval
    (algebraMap K (AlgebraicClosure K) (BinaryIRSProfile.domain i))=0:=by
   rw[eval_map_apply,zeros,map_zero]
  exact (points _ mapped).1 i rfl
 have jfac:NativeExteriorFactor6430 f den rho:=by
  intro u capU tests
  exact native_exterior_factor_jetcap1 f den red mzero
   (spatialCap6430 f+2*1445*rho.natDegree) plan6430.s (q*plan6430.seed) plan6430.J 1445
   rho mon simple (fun x hx=> (points x hx).2.2) u capU tests
 have kcap: ∀ i,f.k i≤3:=fun i=> d.orders ▸ low.orderCap i
 exact exterior_jetcap1_certificate_6430 hq f wfLo wfHi height kcap plane deriv evCap vCap U P Az
  (fun t ht=>native t (sub ht)) (fun t ht=>agreement t (sub ht)) floor gap d s mid mzero R T normal band den red stable rho mon.ne_zero away
  countSup bad (price.trans (cm.trans reserve)) (fun t ht=>units t (sub ht)) jfac
