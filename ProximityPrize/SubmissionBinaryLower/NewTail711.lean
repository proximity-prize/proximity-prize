import ProximityPrize.SubmissionBinaryLower.FreshPayer49
import ProximityPrize.SubmissionBinaryLower.BandContact70
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" =>Polynomial K
local notation "LP" =>LocalPoly (Polynomial K)
noncomputable local instance tailOne:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance tailTwo:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance tailThree:CommRing (Fibre K):=AddMonoidAlgebra.commRing
open ug8 ukL
variable {U:Type*} [AddCommGroup U] [Module K U]
theorem uBi5 (F:(Fibre K)[X]) (a L:Fibre K)
 (g:U→ₗ[K] (Fibre K)[X]) (Q:ℕ->U→ₗ[K] Fibre K) (u:U)
 (mR J T H d b:ℕ) (hT:H<=T) (hd:d<=J)
 (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
 (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
 (hG: ∀ j,j<b->Bounds ((g u).coeff j) (mR+2*j) J T)
 (hQ: ∀ i< b,Bounds (Q i u) (mR+2*i) (J+5*i-d) (T+i*H-H)):
 ∀ i< b,errorTerm F a L g Q i u∈supp (ugH mR J T H i):=by
 have step (i:ℕ) (hi:i<=b) (j:ℕ) (hj:i+j<b):
  Bounds ((layer F a g Q i u).coeff j) (mR+2*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=>simpa [layer] using hG j (by omega)
  | succ i ih=>
   have ha':=ha.mul (ih (by omega) (j+1) (by omega))
   have hf':=(hF j).mul (hQ i (by omega))
   change Bounds (((Polynomial.C a*(layer F a g Q i u)-F*Polynomial.C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply (ha'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply hf'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i hi
 apply (in_box _ _ _ _).mpr
 have one:=step i hi.le 0 (by omega)
 have two:=hL.mul (hQ i hi)
 change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
 apply (one.mono (by omega) le_rfl le_rfl).sub
 exact two.mono (by omega) (by omega) (by omega)
variable {s J T H d b:ℕ}
theorem uBlY (F:(Fibre K)[X]) (a L:Fibre K) (g:U→ₗ[K] (Fibre K)[X])
 (v:U × ut0 K s J T H d b) (hH:H<=T) (hd:d<=J)
 (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
 (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
 (hG: ∀ j,j<b->Bounds ((g v.1).coeff j) (s+2*j) J T)
 (zero:urh F a L g v=0):remainderConditions F a L b (g v.1):=
 by
  let gg:=g.comp (LinearMap.fst K U (ut0 K s J T H d b))
  let qq:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov:=uBi5 F a L gg qq v s J T H d b hH hd hF ha hL hG (uAkp v)
  exact uAhl F a L gg qq b (ugH s J T H) v cov zero
theorem restore {A:Type*} [CommRing A] (F:A[X]) (a L:A) (eq:F.coeff 0=a*L)
 (n:ℕ) (G V:A[X]) (h:remainderConditions F a L n G):
 remainderConditions F a L n (G+F*V):=by
 induction n generalizing G V with
 | zero=>exact True.intro
 | succ n ih =>
  obtain ⟨q,hq,hs⟩:=h
  refine ⟨q+a*V.coeff 0,?_,?_⟩
  ·rw[coeff_add,mul_coeff_zero,eq,hq]
   ring
  have aux:Polynomial.C a*(G+F*V)-F*Polynomial.C (q+a*V.coeff 0)=
   Polynomial.C a*G-F*Polynomial.C q+(F*(Polynomial.C a*V.divX))*Polynomial.X:=by
   have e:=V.divX_mul_X_add
   rw[map_add,map_mul]
   linear_combination -F*Polynomial.C a*e
  have hd (Q:A[X]):(Q*Polynomial.X).divX=Q:=by ext j;rw[coeff_divX,coeff_mul_X]
  rw[aux,divX_add,hd]
  exact ih _ _ hs
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" =>Polynomial K
local notation "LP" =>LocalPoly (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
open scoped Classical
open ucK ug8
def pad (J:ℕ):ℕ:=2*J+1
abbrev Pick (m M s r J q T:ℕ):=
 {a:Seeds m s q T // chosen M r J a.1.1}
def uo0 (J s r:ℕ):ℕ:=if r<s then J else J+s
abbrev RV (K:Type*) {I:Type*} (M r:I->ℕ) (J s q T:ℕ):=
 (i:I)->Pick (pad J) (M i) s (r i) (uo0 J s (r i)) q T->K
abbrev AV (K:Type*) {I:Type*} (M k r:I->ℕ) (J s q T H:ℕ):=
 (i:I)->Pick (pad J-k i) (M i-k i) (s-1) (r i) (uo0 J s (r i)-5) q (T-H)->K
def wqs {m M s r J q T:ℕ}:
 (Pick m M s r J q T->K)→ₗ[K] (Seeds m s q T->K):=
 LinearMap.pi fun a =>if h:chosen M r J a.1.1 then LinearMap.proj ⟨a,h⟩ else 0
theorem uAhN {m M s r J q T:ℕ} (v:Pick m M s r J q T->K)
 (i:LocalBasisIdx m s) (hn:decode (localWidth q T) (wqs v) i≠0):
 chosen M r J i.1:=by
 by_contra bad
 apply hn
 have e:(fun j =>wqs v ⟨i,j⟩)=(0:Fin (localWidth q T i)->K):=by
  funext j
  simp [wqs,bad]
 unfold decode
 rw[e,map_zero]
 rfl
theorem uCOA {m M s r J q T:ℕ} (v:Pick m M s r J q T->K)
 (z:∀i,decode (localWidth q T) (wqs v) i=0):v=0:=by
 funext a
 rcases a with ⟨⟨i,j⟩,h⟩
 have e:=congrArg (fun p:K[X] =>p.coeff j.val) (z i)
 simp only [uAAY,coeff_zero] at e
 simpa [wqs,h] using e
variable {I:Type*} {w W WF J s q T H:ℕ}
variable (M k r:I->ℕ) (x:I->K) (y:I->K[X]) (fc:KerDIdx w WF 1->K[X])
def zIf:
 AV K M k r J s q T H→ₗ[K] ucz.Aux K (fun _=>pad J) k s 1 q T H:=
 LinearMap.pi fun i =>wqs.comp (LinearMap.proj i)
def system:
 (Global K w W s q T × AV K M k r J s q T H)→ₗ[K] RV K M r J s q T:=
 LinearMap.pi fun i =>LinearMap.pi fun a =>
  (LinearMap.proj a.1).comp ((LinearMap.proj i).comp
   ((primary (fun _=>pad J) k x y fc).comp
    ((LinearMap.fst K _ _).prod ((zIf M k r).comp (LinearMap.snd K _ _)))))
def zwa {m s q T:ℕ}:(Seeds m s q T->K)→ₗ[K] (Fibre K)[X] where
 toFun v:=multiplier (decode (localWidth q T) v)
 map_add' a b:=by simp only[multiplier,decode_add,locC,map_add,add_mul,Finset.sum_add_distrib]
 map_smul' a b:=by
  simp only[multiplier,uASx,locC,map_mul,mul_assoc,<-Finset.mul_sum]
  rw[Algebra.smul_def];rfl
def residual (i:I):
 (Global K w W s q T × AV K M k r J s q T H)→ₗ[K] (Fibre K)[X]:=
 (localSource (x i) (y i)).comp (LinearMap.fst K _ _) -
  (LinearMap.mulLeft K (localized (x i) (y i) fc)).comp
   (zwa.comp ((LinearMap.proj i).comp ((zIf M k r).comp (LinearMap.snd K _ _))))
variable [CharP K 2]
theorem uDHe (hw:0<w) (hs:1<=s) (hJ:5<=J) (ht:H<=T)
 (hM:∀i,M i<=pad J)
 (hy:∀i,(y i).natDegree<=q)
 (bf:∀e,fc e≠0->uck.grade e.1<=5)
 (hf:mixed q (∑ e,cC (fc e)*ucS e.1)<=H)
 (u:Global K w W s q T × AV K M k r J s q T H)
 (bg:∀e,decode (width q T) u.1 e≠0->uck.grade e.1<=J)
 (hu:system M k r x y fc u=0) (i:I):
 twOrdGE (residual M k r x y fc i u) (M i)/\
 ∀ _:r i<s,∀a,a<=uo0 J s (r i)->Bounds ((residual M k r x y fc i u).coeff a) (r i+2*a) (uo0 J s (r i)) T:=by
 have hj:J<=uo0 J s (r i):=by unfold uo0;split <;>omega
 have step:=uBUo (k:=k i) (r:=r i) hw hs (hJ.trans hj) ht (hM i) (x i) (y i) (hy i) fc
  (decode (width q T) u.1) (decode (localWidth q (T-H)) (wqs (u.2 i)))
  bf (fun e he =>(bg e he).trans hj) (fun j h =>(uAhN _ _ h).2) hf
  (u0F (fun e:KerDIdx w W s =>q*uck.grade e.1) T u.1)
  (u0F (fun e:LocalBasisIdx (pad J-k i) (s-1) =>q*localWeight e.1)
   (T-H) (wqs (u.2 i)))
 have checked:=(step (by
  intro j hj n hn
  have hl:n<localWidth q T j:=by unfold localWidth;omega
  exact congrFun (congrFun hu i) ⟨⟨j,n,hl⟩,hj⟩))
 exact ⟨checked.1,fun h a ha =>checked.2 a (by unfold pad;rw[uo0,if_pos h] at ha ⊢;omega)⟩
end
end ProximityPrize.SubmissionBinaryLower.uia
end
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
open Residual6477
namespace Wall4
private theorem ufc0:affineMoments 1048575 2018 13321 2019=![2039190,2743390280,0,2876649091155860,0x3c6e63bf01fe1f63,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2018 13321 13321=![24852277,177708363852,0,0x29603b7f7152cc4,0x5a5143b7ce7d7dd1fc,0,0,0]:=by
 apply udB 1048575 2018 13321 2019 5651 0 2018 0 2019 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2018 13321 13322=![24854295,177735245630,0,0x2961d5ae47bf001,0x5a5679b6c1b5c31321,0,0,0]:=by
 rw[show (13322:ℕ)=13321+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 2018 13321 15340=![26890457,206229635682,1370676050,0x30043b1d10f640a,0x7107d34737b2db2043,0x11dd48f59b85724d1,19642130210740,1383354548690]:=by
 apply udB 1048575 2018 13321 13322 1009 1 2018 2 2016 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2017 13317 2018=![2037171,2739315938,0,2872376840030381,0x3c4fc2a040594675,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2017 13317 13318=![24834921,177541066888,0,0x295642c06870375,0x5a36372af88d86c615,0,0,0]:=by
 apply udB 1048575 2017 13317 2018 5650 0 2017 0 2018 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2017 13317 15334=![26869065,205998402424,1368639888,0x2ff672c724dff45,0x70de363ab4cbca5b4d,0x11d50ead5b83a6a28,19606792621248,1380615232752]:=by
 apply udB 1048575 2017 13317 13318 1008 1 2016 2 2016 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2017 13317 15335=![26869065,205998402424,1368639888,0x2ff672c724dff45,0x70de363ab4cbca5b4d,0x11d50ead5b83a6a28,19606792621248,1380615232752]:=by
 rw[show (15335:ℕ)=15334+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 4488 2018=32892811213/\localMoment 4488 2018=122344942051160:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4488 2017=32879686212/\localMoment 4488 2017=122283300079704:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4487 2017=32863612285/\localMoment 4487 2017=122202042602591:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 4876 2018=39436850835/\localMoment 4876 2018=156701666513672:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 4874 2017=39385600219/\localMoment 4874 2017=156431210568032:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5388 2018=49002409363/\localMoment 5388 2018=211185842449160:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5386 2017=48942804443/\localMoment 5386 2017=210845992636768:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 5658 2018=54472932958/\localMoment 5658 2018=244441555385960:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 5655 2017=54387924501/\localMoment 5655 2017=243932105852175:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1504,8187281408,180,96,428069,15455200816,(if q=1 then 23640385072 else 39554262231),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 4488 21393 23026795639 393853999 q (384033940*q)
  (5936200000000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨4488,2018,900,1170,388,13321,383949184,23026795639,393853999,5936200000000000000,91633955550,1867056,15652928994⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999975015096*t+2392596935340*n₀+1196149260247*n₁-1094999309415*n₃-75783049502*tau+33499240126*E<=294444661607183916
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
attribute [local irreducible] rankKerD localMoment in
theorem endpoints (t n₀ n₁ n₃ E tau:ℤ):
 plan.rawMargin 1 5 0 t n₀ n₁ n₃ E tau=-3037216320565189803300+10316149475714276*t+24682880780549768*n₀+12339901113444274*n₁-11296402237521604*n₃-781754246037918*tau+346324951429368*E/\
 plan.rawMargin 1 42 0 t n₀ n₁ n₃ E tau=-3037418319920750410242+10316148481558871*t+24683014192214262*n₀+12340035714579366*n₁-11295534111842796*n₃-781804885713774*tau+345590073306068*E/\
 plan.rawMargin 1 42 37 t n₀ n₁ n₃ E tau=-3037595828241522122085+10316097841883015*t+24683149800603462*n₀+12340171322968566*n₁-11295574794359556*n₃-781703531024068*tau+345667219411924*E/\
 plan.rawMargin 2 10 0 t n₀ n₁ n₃ E tau=-6074432633220532325508+20632298924559487*t+49365761496811898*n₀+24679802194748764*n₁-22592804445621214*n₃-1563508490039674*tau+692649901956248*E/\
 plan.rawMargin 2 84 0 t n₀ n₁ n₃ E tau=-6074836631931653539392+20632296936248677*t+49366028320140886*n₀+24680071397018948*n₁-22591068194263598*n₃-1563609769391386*tau+691180145709648*E/\
 plan.rawMargin 2 84 74 t n₀ n₁ n₃ E tau=-6075191648573196963078+20632195656896965*t+49366299536919286*n₀+24680342613797348*n₁-22591149559297118*n₃-1563407060011974*tau+691334437921360*E:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 all_goals
  norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
   Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
   loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>ring
theorem test (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t) (ec:E+3*n₃<=285962)
 (short41b:1000*t+1278*(2*n₀+n₁)<=317345000+1210*n₃):
 plan.Pass q t n₀ n₁ n₃ E tau\/rawFail t n₀ n₁ n₃ E tau:=by
 by_cases good:plan.Pass q t n₀ n₁ n₃ E tau
 ·exact Or.inl good
 have w:plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [Wall4.plan]
  constructor <;> norm_num <;> linarith only[short41b,hn0,ec,ht,hv,hn1]
 exact Or.inr (failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w good)
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
end Wall4
namespace hot0
private theorem ufc0:affineMoments 1048575 1900 15220 1901=![1807851,2289944600,0,2401177513972700,0x2f7e5ff02076a093,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1900 15220 15221=![27122511,218996094860,0,0x32fd2ba9e44ee28,0x7ee96e8ae167898a73,0,0,0]:=by
 apply udB 1048575 1900 15220 1901 6660 0 1900 0 1901 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 1900 15220 17121=![28927511,247612264660,1144069800,0x39a6d3500d6260e,0x98b88c27ce7699c5ec,0x10d3568c0ed60e541,18499895360800,1087153004800]:=by
 apply udB 1048575 1900 15220 15221 950 1 1899 2 1899 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1899 15216 1900=![1805950,2286332700,0,2397390167736150,0x2f64cf40a1074e0b,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1899 15216 15216=![27099692,218737533194,0,0x32edc254799f1f6,0x7eb85ac570e9b10d89,0,0,0]:=by
 apply udB 1048575 1899 15216 1900 6658 0 1899 0 1900 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1899 15216 15217=![27101591,218766428378,0,0x32ef7b3c2c58a7f,0x7ebec0aa29d8eb5c79,0,0,0]:=by
 rw[show (15217:ℕ)=15216+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 1899 15216 17115=![28904691,247344660879,1142262901,0x3996e001ea0b4d2,0x98834d6d4892771ba6,0x10cb5688b06e819dd,18465535365615,1084863063999]:=by
 apply udB 1048575 1899 15216 15217 949 1 1899 2 1897 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1899 15216 17116=![28904692,247344677994,1142264800,0x3996e044c506a8c,0x98834e84a2f4a185c4,0x10cb58789ed51249b,18465567867000,1084866670200]:=by
 rw[show (17116:ℕ)=17115+1 by decide,momentsNext,ufa3]
 decide +kernel
private theorem loc0:rankKerD 5158 1900=42400613111/\localMoment 5158 1900=174420129251293:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5158 1899=42381999139/\localMoment 5158 1899=174327492489357:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5157 1899=42364207947/\localMoment 5157 1899=174226438022313:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5656 1900=51737095946/\localMoment 5656 1900=229800250027195:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5654 1899=51674679915/\localMoment 5654 1899=229435492788605:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5992 1900=58568975378/\localMoment 5992 1900=273132017028907:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5990 1899=58500730755/\localMoment 5990 1899=272714727878605:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6354 1900=66409722885/\localMoment 6354 1900=325580006566545:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6351 1899=66312618774/\localMoment 6351 1899=324947908893925:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1684,8639707000,180,88,428077,17310039422,(if q=1 then 25947649270 else 43241373751),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5158 22820 24299337991 441188151 q (343094142*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨5158,1900,834,1196,498,15220,343014342,24299337991,441188151,5939999900000000000,98663875645,2388408,22667374285⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999970669075*t+2461747249369*n₀+1230743150832*n₁-1080779362424*n₃-62447985698*tau+51882982324*E<=301576995544287269
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
end hot0
namespace hot1
private theorem ufc0:affineMoments 1048575 1890 14916 1891=![1788886,2253996360,0,2363483106188820,0x2e8088787aac1343,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1890 14916 14917=![26414539,209195674602,0,0x30b50545bb5a42e,0x76d3ba39ae4119e992,0,0,0]:=by
 apply udB 1048575 1890 14916 1891 6513 0 1890 0 1891 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 1890 14916 16807=![28200589,236962501557,1126105155,0x372c0cfdb3ac050,0x8f629b0c810d8b4d2c,0x103eaf720c4b63692,17861436059985,1064451568005]:=by
 apply udB 1048575 1890 14916 14917 945 1 1889 2 1889 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1889 14912 1890=![1786995,2250422370,0,2359735511411565,0x2e675e8fb5da1e55,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1889 14912 14912=![26392064,208945307760,0,0x30a618fb501a8b0,0x76a514fec95a8dfda8,0,0,0]:=by
 apply udB 1048575 1889 14912 1890 6511 0 1889 0 1890 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1889 14912 14913=![26393953,208973476528,0,0x30a7c6cd738a0c0,0x76ab31cfd25c7fa1a8,0,0,0]:=by
 rw[show (14913:ℕ)=14912+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 1889 14912 16801=![28178113,236703187664,1124317216,0x371c982de7a9260,0x8f2fea8a2fcebc98e0,0x1036e7736b1024f38,17828015900416,1062197575424]:=by
 apply udB 1048575 1889 14912 14913 944 1 1889 2 1887 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1889 14912 16802=![28178114,236703204465,1124319105,0x371c986f88a495e,0x8f2feb976230152c9e,0x1036e957afef79776,17828047637505,1062201143745]:=by
 rw[show (16802:ℕ)=16801+1 by decide,momentsNext,ufa3]
 decide +kernel
private theorem loc0:rankKerD 5049 1890=40305602655/\localMoment 5049 1890=162759046702275:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5049 1889=40287862710/\localMoment 5049 1889=162672106315185:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5048 1889=40270567644/\localMoment 5048 1889=162575787826872:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5535 1890=49162441140/\localMoment 5535 1890=214257604328325:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5533 1889=49102215884/\localMoment 5533 1889=213911954275277:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5882 1890=56032601838/\localMoment 5882 1890=257025724466632:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5880 1889=55966447740/\localMoment 5880 1889=256627514159800:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6507 1890=69555289338/\localMoment 6507 1890=347781196552257:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6504 1889=69455051700/\localMoment 6504 1889=347116580813240:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1655,8506421340,180,89,428076,17008844160,(if q=1 then 25513168348 else 42523008824),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5049 22476 23924332583 433502063 q (349171548*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨5049,1890,833,1458,486,14916,349092168,23924332583,433502063,5939999900000000000,95525088841,2309472,21501734877⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999971588975*t+2454800724876*n₀+1227267195434*n₁-1074775497853*n₃-63385705328*tau+50566116943*E<=301022709755924624
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
end hot1
namespace hot2
private theorem ufc0:affineMoments 1048575 1996 15661 1997=![1995003,2654683992,0,2783633939569404,0x39d6fc4dbeb6925b,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1996 15661 15661=![29275179,243497721224,0,0x38b1946816c1dcc,0x9137c7485b3817f95b,0,0,0]:=by
 apply udB 1048575 1996 15661 1997 6832 0 1996 0 1997 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 1996 15661 15662=![29277175,243528980580,0,0x38b37162d30c18e,0x913ee701ca44adfc75,0,0,0]:=by
 rw[show (15662:ℕ)=15661+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 1996 15661 17658=![31269183,276052162862,1326344994,0x4045f940949ebe2,0xaf7462b7cb427a7b4e,0x141899a6f4e4a0a15,22095912592044,1324023641010]:=by
 apply udB 1048575 1996 15661 15662 998 1 1996 2 1994 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1995 15657 1996=![1993006,2650697980,0,2779454309029510,0x39b958ce310aca53,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1995 15657 15658=![29255527,243283343002,0,0x38a4cd4214e76b1,0x910fd36e1c7a116637,0,0,0]:=by
 apply udB 1048575 1995 15657 1996 6831 0 1995 0 1996 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1995 15657 17652=![31245539,275765313872,1324352986,0x4034e049ed93dc3,0xaf3974f3bc1e6b94f6,0x140f7c6f177b102dd,22056767644832,1321372943030]:=by
 apply udB 1048575 1995 15657 15658 997 1 1994 2 1994 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1995 15657 17653=![31245539,275765313872,1324352986,0x4034e049ed93dc3,0xaf3974f3bc1e6b94f6,0x140f7c6f177b102dd,22056767644832,1321372943030]:=by
 rw[show (17653:ℕ)=17652+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 5307 1996=46988984702/\localMoment 5307 1996=199612724319373:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5307 1995=46969416908/\localMoment 5307 1995=199511745259197:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5306 1995=46950227681/\localMoment 5306 1995=199399360930665:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5813 1996=57215280375/\localMoment 5813 1996=262116471701097:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5811 1995=57148681976/\localMoment 5811 1995=261714554769885:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 6182 1996=65317416327/\localMoment 6182 1996=315132743822373:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 6180 1995=65244182570/\localMoment 6180 1995=314668948237875:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6393 1996=70194676685/\localMoment 6393 1996=348443462038057:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6390 1995=70094010875/\localMoment 6390 1995=347778817809605:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1732,8955584695,180,86,428079,17798927228,(if q=1 then 26752414771 else 44606462545),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5307 23645 25187626703 453664343 q (333666543*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨5307,1996,875,1086,506,15661,333582711,25187626703,453664343,5939999900000000000,110858762000,2532024,24744062101⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999968716880*t+2456275188627*n₀+1228010901670*n₁-1091092916170*n₃-63754938030*tau+49498649734*E<=300740845032553144
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
end hot2
namespace tagAlt21
private theorem ufc0:affineMoments 1048575 900 18152 901=![406351,243810600,0,255653577989700,0x2654e244cc734dd,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 900 18152 18153=![15941777,148242050702,0,0x2283e7ebd3b9dbe,0x660e539183ac5ac12d,0,0,0]:=by
 apply udB 1048575 900 18152 901 8626 0 900 0 901 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 900 18152 19053=![16346777,155715313502,121702800,0x244158bfe4ec998,0x6de54dee6688eea844,0x20f1d914a5368d87,2263946063400,54796837800]:=by
 apply udB 1048575 900 18152 18153 450 1 899 2 899 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 899 18148 900=![405450,242999700,0,254803288927650,0x262962449073b55,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 899 18148 18148=![15920026,147996068548,0,0x22753e89050a542,0x65dbc194e70f169f05,0,0,0]:=by
 apply udB 1048575 899 18148 900 8624 0 899 0 900 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 899 18148 18149=![15920925,148012383600,0,0x2276377ba1189d3,0x65e01095d2fd61d629,0,0,0]:=by
 rw[show (18149:ℕ)=18148+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 899 18148 19047=![16325025,155467287301,121296901,0x2432902c8993336,0x6db1a43af3814be7f0,0x20d3af4e7ac6239b,2255849188347,54553028999]:=by
 apply udB 1048575 899 18148 18149 449 1 899 2 897 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 899 18148 19048=![16325026,155467306348,121297800,0x24329076f08e54c,0x6db1a594eec1b6eaca,0x20d3bfa2f50486dd,2255866311600,54553837200]:=by
 rw[show (19048:ℕ)=19047+1 by decide,momentsNext,ufa3]
 decide +kernel
private theorem loc0:rankKerD 6197 900=32196236103/\localMoment 6197 900=142898437395967:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 6197 899=32162999847/\localMoment 6197 899=142739655922583:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 6196 899=32152255994/\localMoment 6196 899=142670580013045:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 7004 900=41462977560/\localMoment 7004 900=206297643367145:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 7002 899=41395424097/\localMoment 7002 899=205892003124723:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 6615 900=36849686520/\localMoment 6615 900=173802836707995:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 6613 899=36788480759/\localMoment 6613 899=173452340586647:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 8629 900=63681548935/\localMoment 8629 900=385752286224895:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 8626 899=63569090549/\localMoment 8626 899=384922095676075:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,2045,8151303601,180,77,428088,21010184885,(if q=1 then 29159391334 else 47814782528),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 6197 21752 22925525267 535612667 q (282666610*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨6197,900,418,2432,807,18152,282628810,22925525267,535612667,5939999900000000000,48587350031,2755098,30745656818⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999965185195*t+2632207291134*n₀+1315993960278*n₁-592695355968*n₃-24807889373*tau+240411159740*E<=360457027705492635
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
theorem nzFailure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (save1p:952193*t+1268492*(n₀+n₁)+86174*E<=313524000000+1009007*n₃)
 (face:2097166<=6*t+8*(n₀+n₁)+E-5*n₃)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 999965185195*t+2632207291134*n₀+1315993960278*n₁-592695355968*n₃-24807889373*tau+240411159740*E<=360457027705492635:=by
 have w:plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [tagAlt21.plan]
  constructor <;> norm_num <;> linarith only[save1p,face,ht,hv,hn0,hn1]
 exact failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w bad
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
end tagAlt21
namespace uAY0
private theorem ufc0:affineMoments 1048575 1864 14756 1865=![1740045,2162295920,0,2267328363166040,0x2bff23abe004e4e6,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1864 14756 14757=![25777179,201922901250,0,0x2f0387ad5330546,0x717666d829464253e2,0,0,0]:=by
 apply udB 1048575 1864 14756 1865 6446 0 1864 0 1865 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc:affineMoments 1048575 1864 14756 16621=![27514427,228638012074,1080279336,0x353bdf7f6adcb12,0x88d5803b79677f168c,0xf69f02b2588b9ffa,16947692944936,1007091062920]:=by
 apply udB 1048575 1864 14756 14757 932 1 1863 2 1863 2 (-2) (by decide) _ _ ufc1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1863 14752 1864=![1738180,2158819560,0,2263683140717220,0x2be6ffeebf5ed646,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1863 14752 14752=![25754968,201678289092,0,0x2ef4f3321da875c,0x714954f6451273d03a,0,0,0]:=by
 apply udB 1048575 1863 14752 1864 6444 0 1863 0 1864 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1863 14752 14753=![25756831,201705772068,0,0x2ef6968d61cb4c7,0x714f3b4cf877ed061a,0,0,0]:=by
 rw[show (14753:ℕ)=14752+1 by decide,momentsNext,ufa1]
 decide +kernel
private theorem ufa3:affineMoments 1048575 1863 14752 16615=![27492215,228384697061,1078540225,0x352cc638b84a216,0x88a48a44dbf3fd899a,0xf62748cdf7459b20,16915554169927,1004928770727]:=by
 apply udB 1048575 1863 14752 14753 931 1 1863 2 1861 2 (-2) (by decide) _ _ ufa2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1863 14752 16616=![27492216,228384713676,1078542088,0x352cc6799f459e8,0x88a48b4c20e8c0e818,0xf62766530648545e,16915585123672,1004932241496]:=by
 rw[show (16616:ℕ)=16615+1 by decide,momentsNext,ufa3]
 decide +kernel
private theorem loc0:rankKerD 5037 1864=39638506107/\localMoment 5037 1864=159361127170938:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5037 1863=39620782353/\localMoment 5037 1863=159274843054762:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 5036 1863=39603745770/\localMoment 5036 1863=159180300999082:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5510 1864=48118717825/\localMoment 5510 1864=208446235468460:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5508 1863=48059291358/\localMoment 5508 1863=208107399238290:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5826 1864=54249009279/\localMoment 5826 1864=246312975717720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5824 1863=54184233880/\localMoment 5824 1863=245927133037110:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6119 1864=60265804420/\localMoment 6119 1864=285295062436730:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6116 1863=60174829230/\localMoment 6116 1863=284722793514802:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1618,8448446738,180,91,428074,16633663836,(if q=1 then 25080013422 else 41844288823),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5037 22212 23761302011 423927251 q (357049001*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨5037,1864,789,1082,473,14756,356970713,23761302011,423927251,5939999900000000000,87738444802,2210802,20322453041⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999972545954*t+2478442094541*n₀+1239086348186*n₁-1102092241570*n₃-63191885199*tau+48004668335*E<=301033918936074274
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 uAY0.plan.Pass q t n₀ n₁ n₃ E tau\/
 hot0.plan.Pass q t n₀ n₁ n₃ E tau\/
 hot2.plan.Pass q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:301276355165<=1000000*t+2475327*n₀+1237537*n₁-1099190*n₃-63112*tau+48622*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:uAY0.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inl good)
 have w0:uAY0.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [uAY0.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ht,ec,hn1,hv]
 have f0:=uAY0.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold uAY0.rawFail at f0
 by_cases good:hot0.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr (Or.inl good))
 have w1:hot0.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [hot0.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ht,ec,hn1,hv]
 have f1:=hot0.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w1 good
 unfold hot0.rawFail at f1
 by_cases good:hot2.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr (Or.inr good))
 have w2:hot2.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [hot2.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ht,ec,hn1,hv]
 have f2:=hot2.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w2 good
 unfold hot2.rawFail at f2
 exfalso
 linarith only[row,f0,f1,f2,hv,hn0,hz]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 rcases pass with pass|pass|pass
 ·exact uAY0.pay hq f window kcap hi n3 d red S P Az native gap pass
 ·exact hot0.pay hq f window kcap hi n3 d red S P Az native gap pass
 ·exact hot2.pay hq f window kcap hi n3 d red S P Az native gap pass
end uAY0
namespace HotPrice75
private theorem ufc0:affineMoments 1048575 1864 14763 1865=![1740045,2162295920,0,2267328363166040,0x2bff23abe004e4e6,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 1864 14763 14763=![25788366,202088015778,0,0x2f0d5f1f4bc85e6,0x7199dd65ad655cbbb6,0,0,0]:=by
 apply udB 1048575 1864 14763 1865 6449 0 1864 0 1865 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 1864 14763 14764=![25790230,202115534010,0,0x2f0f030447e2252,0x719fc6cd0ec78443da,0,0,0]:=by
 rw[show (14764:ℕ)=14763+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 1864 14763 16628=![27527478,228842804638,1080278404,0x354814618ff5ce2,0x890451b2821338c45c,0xf6bb1f8d93585252,16955239402992,1007089324740]:=by
 apply udB 1048575 1864 14763 14764 932 1 1864 2 1862 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 1863 14759 1864=![1738180,2158819560,0,2263683140717220,0x2be6ffeebf5ed646,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 1863 14759 14760=![25769876,201898264088,0,0x2f020fbe92a2344,0x717890a67b67a0d756,0,0,0]:=by
 apply udB 1048575 1863 14759 1864 6448 0 1863 0 1864 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 1863 14759 16622=![27505260,228589337700,1078541156,0x3538f8c9688b108,0x88d34f750d3f2e724c,0xf6437796b14e7c1a,16923119426584,1004930505180]:=by
 apply udB 1048575 1863 14759 14760 931 1 1862 2 1862 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 1863 14759 16623=![27505260,228589337700,1078541156,0x3538f8c9688b108,0x88d34f750d3f2e724c,0xf6437796b14e7c1a,16923119426584,1004930505180]:=by
 rw[show (16623:ℕ)=16622+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 5000 1864=39010332280/\localMoment 5000 1864=155886149937590:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 5000 1863=38992910964/\localMoment 5000 1863=155801729614126:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4999 1863=38976012280/\localMoment 4999 1863=155708571512810:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 5473 1864=47425282769/\localMoment 5473 1864=204285362718322:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 5471 1863=47366469540/\localMoment 5471 1863=203951786689722:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5826 1864=54249009279/\localMoment 5826 1864=246312975717720:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5824 1863=54184233880/\localMoment 5824 1863=245927133037110:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 6082 1864=59488343807/\localMoment 6082 1864=280160165429848:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 6079 1863=59398164820/\localMoment 6079 1863=279595696852730:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1618,8409579520,180,91,428074,16633663419,(if q=1 then 25041145787 else 41766553553),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 5000 22219 23652023251 423927251 q (357049053*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨5000,1864,826,1082,473,14763,356970765,23652023251,423927251,5939999900000000000,92475496169,2210802,20330190848⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999972538085*t+2457213184825*n₀+1228472004517*n₁-1085170165880*n₃-63161916054*tau+50768750289*E<=301142857729750860
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 hot0.plan.Pass q t n₀ n₁ n₃ E tau\/
 hot1.plan.Pass q t n₀ n₁ n₃ E tau\/
 hot2.plan.Pass q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:301158345376<=1000000*t+2457319*n₀+1228544*n₁-1085106*n₃-63156*tau+50796*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:hot0.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inl good)
 have w0:hot0.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [hot0.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ht,ec,hn1,hv]
 have f0:=hot0.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold hot0.rawFail at f0
 by_cases good:hot1.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr (Or.inl good))
 have w1:hot1.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [hot1.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ht,ec,hv,hn1]
 have f1:=hot1.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w1 good
 unfold hot1.rawFail at f1
 by_cases good:hot2.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr (Or.inr good))
 have w2:hot2.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [hot2.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ht,ec,hn1,hv]
 have f2:=hot2.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w2 good
 unfold hot2.rawFail at f2
 exfalso
 linarith only[row,f1,f0,f2,hv,hn0,ec]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 rcases pass with pass|pass|pass
 ·exact hot0.pay hq f window kcap hi n3 d red S P Az native gap pass
 ·exact hot1.pay hq f window kcap hi n3 d red S P Az native gap pass
 ·exact hot2.pay hq f window kcap hi n3 d red S P Az native gap pass
end HotPrice75
namespace Tag76
private theorem ufc0:affineMoments 1048575 700 26701 701=![246051,114823800,0,120401308673100,0xe0ad293b2228ef,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 700 26701 26701=![18459051,249642036800,0,0x3a1fcf745124c04,0xfca6efb15c8e677caf,0,0,0]:=by
 apply udB 1048575 700 26701 701 13000 0 700 0 701 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 700 26701 26702=![18459751,249660727500,0,0x3a20eca6cb15dce,0xfcae32d5f81879e671,0,0,0]:=by
 rw[show (26702:ℕ)=26701+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 700 26701 27402=![18704751,256259761550,57289050,0x3baa41d28ab8202,0x106c8ce966225288a36,0x168d3a29e3bca021,1549740383100,20065459050]:=by
 apply udB 1048575 700 26701 26702 350 1 700 2 698 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 699 26697 700=![245350,114333100,0,119886773165950,0xdf65957cd805a7,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 699 26697 26698=![18430951,249229794898,0,0x3a073d25fe551e9,0xfc34d64646f62dc3db,0,0,0]:=by
 apply udB 1048575 699 26697 700 12999 0 699 0 700 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 699 26697 27396=![18675251,255808916048,57044050,0x3b8f62790d6c793,0x1064739a149655e672e,0x167394d5628905d9,1542856128800,19951125950]:=by
 apply udB 1048575 699 26697 26698 349 1 698 2 698 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 699 26697 27397=![18675251,255808916048,57044050,0x3b8f62790d6c793,0x1064739a149655e672e,0x167394d5628905d9,1542856128800,19951125950]:=by
 rw[show (27397:ℕ)=27396+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 9196 700=57046144156/\localMoment 9196 700=363185407144355:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 9196 699=56967761094/\localMoment 9196 699=362666895283695:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 9195 699=56955140540/\localMoment 9195 699=362548599488265:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 10471 700=74299551256/\localMoment 10471 700=536156427623705:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 10469 699=74168176835/\localMoment 10469 699=535084270466845:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 9517 700=61175426203/\localMoment 9517 700=402559764104357:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 9515 699=61065122780/\localMoment 9515 699=401731671901705:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 13296 700=120641229806/\localMoment 13296 700=1097703717070255:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 13293 699=120418430279/\localMoment 13293 699=1095394846706237:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,3003,11084986232,180,59,428106,30853726526,(if q=1 then 41936615606 else 68447475989),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 9196 29501 31176741179 786813099 q (192450786*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨9196,700,321,4100,1275,26701,192421386,31176741179,786813099,5939999900000000000,70154930920,5036250,82648096325⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999928010770*t+2702880849044*n₀+1351366062959*n₁+189776614837*n₃-13117717956*tau+514760289224*E<=441145577038941201
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
theorem tagPrice (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (ht:tau<=t) (guard:2097163+11*n₃<=7*t+8*(n₀+n₁))
 (a:rawFail t n₀ n₁ n₃ E tau) (b:tagAlt21.rawFail t n₀ n₁ n₃ E tau):
 1000000*t+2703115*n₀+1351504*n₁+190079*n₃-13118*tau+514859*E<441195186362:=by
 unfold rawFail at a
 unfold tagAlt21.rawFail at b
 linarith only[a,b,ht,guard,hn0,hn1]
theorem nzPrice (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (ht:tau<=t)
 (a:tagAlt21.rawFail t n₀ n₁ n₃ E tau)
 (b:999971035793*t+2484905026352*n₀+1242323047290*n₁-1028274848393*n₃-54435725617*tau+71051850150*E<=307912310396178388)
 (c:999974775281*t+2537169062614*n₀+1268448645695*n₁-1008999836267*n₃-47805456307*tau+86150361786*E<=313471635085233951):
 6*t+8*(n₀+n₁)+E-5*n₃<2097166:=by
 unfold tagAlt21.rawFail at a
 linarith only[a,b,c,ht,hn0,hn1]
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Tag76.plan.Pass q t n₀ n₁ n₃ E tau\/
 tagAlt21.plan.Pass q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (guard:2097163+11*n₃<=7*t+8*(n₀+n₁))
 (row:441195186362<=1000000*t+2703115*n₀+1351504*n₁+190079*n₃-13118*tau+514859*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:Tag76.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inl good)
 have w0:Tag76.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [Tag76.plan]
  constructor <;> norm_num <;> linarith only[saved,row,hv,ht,hn0,hn1]
 have f0:=Tag76.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold Tag76.rawFail at f0
 by_cases good:tagAlt21.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact (Or.inr good)
 have w1:tagAlt21.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [tagAlt21.plan]
  constructor <;> norm_num <;> linarith only[saved,row,hn0,ht,hv,hn1]
 have f1:=tagAlt21.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w1 good
 unfold tagAlt21.rawFail at f1
 exfalso
 linarith only[row,f0,f1,guard,hn0,hn1,ht]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 rcases pass with pass|pass
 ·exact Tag76.pay hq f window kcap hi n3 d red S P Az native gap pass
 ·exact tagAlt21.pay hq f window kcap hi n3 d red S P Az native gap pass
end Tag76
namespace Direct76
private theorem ufc0:affineMoments 1048575 2018 13337 2019=![2039190,2743390280,0,2876649091155860,0x3c6e63bf01fe1f63,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufc1:affineMoments 1048575 2018 13337 13337=![24884573,178138821092,0,0x2979e3bf4fbcf0c,0x5aa4c0fd97c5067f04,0,0,0]:=by
 apply udB 1048575 2018 13337 2019 5659 0 2018 0 2019 0 0 (by decide) _ _ ufc0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufc2:affineMoments 1048575 2018 13337 13338=![24886591,178165735158,0,0x297b7e6c4621429,0x5aa9fa3166cc0d22d9,0,0,0]:=by
 rw[show (13338:ℕ)=13337+1 by decide,momentsNext,ufc1]
 decide +kernel
private theorem ufc:affineMoments 1048575 2018 13337 15356=![26922753,206692703802,1370676050,0x301fd4f71046c12,0x71689a7de090ec7c4b,0x11e26422fef296fb1,19664061027540,1383354548690]:=by
 apply udB 1048575 2018 13337 13338 1009 1 2018 2 2016 2 (-2) (by decide) _ _ ufc2
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa0:affineMoments 1048575 2017 13333 2018=![2037171,2739315938,0,2872376840030381,0x3c4fc2a040594675,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem ufa1:affineMoments 1048575 2017 13333 13334=![24867201,177971214032,0,0x296fe644f72df25,0x5a89a03c74c9cb34a5,0,0,0]:=by
 apply udB 1048575 2017 13333 2018 5658 0 2017 0 2018 0 0 (by decide) _ _ ufa0
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa2:affineMoments 1048575 2017 13333 15350=![26901345,206461095872,1368639888,0x301206e99493cf5,0x713ee19ce6926cf7dd,0x11da27e9a2efdd128,19628690859456,1380615232752]:=by
 apply udB 1048575 2017 13333 13334 1008 1 2016 2 2016 2 (-2) (by decide) _ _ ufa1
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem ufa:affineMoments 1048575 2017 13333 15351=![26901345,206461095872,1368639888,0x301206e99493cf5,0x713ee19ce6926cf7dd,0x11da27e9a2efdd128,19628690859456,1380615232752]:=by
 rw[show (15351:ℕ)=15350+1 by decide,momentsNext,ufa2]
 decide +kernel
private theorem loc0:rankKerD 4488 2018=32892811213/\localMoment 4488 2018=122344942051160:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc1:rankKerD 4488 2017=32879686212/\localMoment 4488 2017=122283300079704:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc2:rankKerD 4487 2017=32863612285/\localMoment 4487 2017=122202042602591:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc3:rankKerD 4876 2018=39436850835/\localMoment 4876 2018=156701666513672:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc4:rankKerD 4874 2017=39385600219/\localMoment 4874 2017=156431210568032:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc5:rankKerD 5388 2018=49002409363/\localMoment 5388 2018=211185842449160:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc6:rankKerD 5386 2017=48942804443/\localMoment 5386 2017=210845992636768:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc7:rankKerD 5658 2018=54472932958/\localMoment 5658 2018=244441555385960:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
private theorem loc8:rankKerD 5655 2017=54387924501/\localMoment 5655 2017=243932105852175:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1481,8108055666,180,97,428068,15225327206,(if q=1 then 23331285720 else 39050999908),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 4488 21409 22804051991 387987911 q (390082398*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨4488,2018,900,1170,388,13337,389997642,22804051991,387987911,5939999900000000000,91942137150,1867056,15667865442⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
def rawFail (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 999975387872*t+2389726426679*n₀+1194714172774*n₁-1092293888745*n₃-75692078029*tau+33921920474*E<=294519780010353812
attribute [local irreducible] rankKerD localMoment in
theorem failure (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau) (ht:tau<=t)
 (width:plan.Width t n₀ n₁ n₃ E tau)
 (bad:¬plan.Pass q t n₀ n₁ n₃ E tau):
 rawFail t n₀ n₁ n₃ E tau:=by
 by_contra h
 unfold rawFail at h
 have hn:0<=t:=hz.trans ht
 apply bad
 refine ⟨width,?_,?_,?_⟩
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    loc0.1,loc0.2,loc1.1,loc1.2,loc2.1,loc2.2,loc3.1,loc3.2,loc4.1,loc4.2,loc5.1,loc5.2,loc6.1,loc6.2,loc7.1,loc7.2,loc8.1,loc8.2] <;>
   linarith only[h,hn,hn0,hn1,hv,he,hz]
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 Direct76.plan.Pass q t n₀ n₁ n₃ E tau
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:294571006716<=1000000*t+2389827*n₀+1194786*n₁-1092226*n₃-75685*tau+33948*E):
 udx q t n₀ n₁ n₃ E tau:=by
 by_cases good:Direct76.plan.Pass q t n₀ n₁ n₃ E tau
 ·exact good
 have w0:Direct76.plan.Width t n₀ n₁ n₃ E tau:=by
  unfold Plan.Width Plan.affineWeight
  dsimp only [Direct76.plan]
  constructor <;> norm_num <;> linarith only[saved,hn0,ec,ht,hv,hn1]
 have f0:=Direct76.failure q hq t n₀ n₁ n₃ E tau hn0 hn1 hv he hz ht w0 good
 unfold Direct76.rawFail at f0
 exfalso
 linarith only[row,f0,saved,ec,plane,ht,he]
theorem pay {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:plan.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact Direct76.pay hq f window kcap hi n3 d red S P Az native gap pass
end Direct76
end ProximityPrize.SubmissionBinaryLower
