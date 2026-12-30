import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ukI
open Polynomial ubi ubw umb ucq
open ubl
open ukM (A)
open u1Q (enabled upper upperSafe u5v uACb uACc uACa)
open usf
open udo
open uke
open u1P
open ubx (linePow ufs)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
lemma choose_DZ'_surplus (d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen:ℕ)(h:0 < m)(hd:d<=s)(ag:0<cHiDen)(ae:0<δNum)(ad:0<δDen)(aa:(W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ))(k:Idx->ℕ)(ai:(δNum:ℚ)/(δDen:ℚ) <
   vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ d m s (k i))/(N:ℚ)):
  ∃ D_Z':ℕ,
   D_ZF<=D_Z' /\
   q₀*((2*A*m-1)/wY)<=D_Z' /\
   ((D_Z':ℚ)<=max ((D_ZF:ℚ)+(q₀:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ))
    ((((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
      (q₀:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ) *
       ((udw wY (2*A*m-1) s -
        udw wY ((2*A*m-1)-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ)) /
     (((m:ℚ)*(m:ℚ))*((δNum:ℚ)/(δDen:ℚ))))+1)) /\
   (Fintype.card Idx*rankKerD m s*(D_Z'+1) +
     q₀*(udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d)) *
      ((2*A*m-1)/wY) <
    (udw wY (2*A*m-1) s-udw wY (2*A*m-1-W_F) (s-d))*(D_Z'+1) +
    (∑ i:Idx,rankKerD (m-k i) (s-d))*(D_Z' - D_ZF+1)):=by
 let W:=2*A*m-1
 let ΔV:=udw wY W s-udw wY (W-W_F) (s-d)
 let δ:ℚ:=(δNum:ℚ)/(δDen:ℚ)
 have av:(0:ℚ)<δ:=div_pos (by exact_mod_cast ae) (by exact_mod_cast ad)
 have f:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have au:(0:ℚ)<(m:ℚ):=by exact_mod_cast h
 have e:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by positivity
 let a:ℚ:=
  ((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
   (q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ)) /
   (((m:ℚ)*(m:ℚ))*δ)
 have p:0<=a:=by dsimp[a];positivity
 let D_Z':ℕ:=max (D_ZF+q₀*(W/wY)) (Nat.floor a+1)
 have g:D_ZF<=D_Z':=(Nat.le_add_right _ _).trans (le_max_left _ _)
 have ac:q₀*(W/wY)<=D_Z':=(Nat.le_add_left _ _).trans (le_max_left _ _)
 have v:W_F<=ceilDivNat (cHiNum*wY) cHiDen:=uBQJ ag aa
 have z:ΔV<=udw wY W s -
   udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):=by
  have am:W-ceilDivNat (cHiNum*wY) cHiDen<=W-W_F:=Nat.sub_le_sub_left v W
  have ah:=uACd wY (s-d) (by norm_num[wY]) am
  exact Nat.sub_le_sub_left ah _
 have t:(D_Z':ℚ)<=max ((D_ZF:ℚ)+(q₀:ℚ)*((W/wY:ℕ):ℚ))
   ((((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
     (q₀:ℚ)*((W/wY:ℕ):ℚ) *
      ((udw wY W s -
       udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ)) /
    (((m:ℚ)*(m:ℚ))*δ))+1):=by
  dsimp only[D_Z']
  rw[Nat.cast_max]
  apply max_le_max
  .push_cast;exact le_rfl
  .have ax:(Nat.floor a:ℚ)<=a:=Nat.floor_le p
   have an:(ΔV:ℚ)<=((udw wY W s -
     udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ):=by
    exact_mod_cast z
   have ar:a <=
     ((rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
      (q₀:ℚ)*((W/wY:ℕ):ℚ) *
       ((udw wY W s -
        udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ)) /
     (((m:ℚ)*(m:ℚ))*δ):=by
    dsimp only[a]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1:(q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ) <=
      (q₀:ℚ)*((W/wY:ℕ):ℚ) *
       ((udw wY W s -
        udw wY (W-ceilDivNat (cHiNum*wY) cHiDen) (s-d):ℕ):ℚ)/(N:ℚ):=by
     apply div_le_div_of_nonneg_right _ f.le
     exact mul_le_mul_of_nonneg_left an (by positivity)
    linarith
   push_cast;linarith
 have ak:=uBP6 d m s W_F h (c:=(W_F:ℚ)/(wY:ℚ)) (by
  have ap:(wY:ℚ)≠0:=by norm_num[wY]
  rw[div_mul_cancel₀ _ ap])
 have x:(∑ i:Idx,rankDiffQ d m s (k i))/(N:ℚ) =
   (∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  unfold rankDiffQ
  rw[<- Finset.sum_div,div_div];ring_nf
 have r:δ<(ΔV:ℚ)/((N:ℚ)*(m:ℚ)*(m:ℚ)) -
   (∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  rw[<- x];exact lt_of_lt_of_le ai (sub_le_sub_right ak _)
 have h1:((N:ℚ)*(m:ℚ)*(m:ℚ))*δ <
   (ΔV:ℚ) - ∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ):=by
  have:=mul_lt_mul_of_pos_left r e
  rw[mul_sub,mul_div_cancel₀ _ e.ne',mul_div_cancel₀ _ e.ne'] at this
  exact this
 have n:(0:ℚ)<((D_Z':ℚ)+1):=by positivity
 have h2:(N:ℚ)*(((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ)) <
   ((D_Z':ℚ)+1)*((ΔV:ℚ) - ∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ)):=by
  have:=mul_lt_mul_of_pos_left h1 n
  linarith
 have w:a<(D_Z':ℚ)+1:=by
  have aw:a<(Nat.floor a:ℚ)+1:=Nat.lt_floor_add_one a
  have ao:((Nat.floor a+1:ℕ):ℚ)<=(D_Z':ℚ):=by exact_mod_cast le_max_right _ _
  push_cast at ao;linarith
 have o:(rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
   (q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ) <=
   ((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ):=by
  have al:(0:ℚ)<(m:ℚ)*(m:ℚ)*δ:=by positivity
  exact (div_le_iff₀ al).mp w.le
 have h3:(N:ℚ)*(rankKerD m (s-d):ℚ)*(D_ZF:ℚ) +
   (q₀:ℚ)*(ΔV:ℚ)*((W/wY:ℕ):ℚ) <=
   (N:ℚ)*(((D_Z':ℚ)+1)*((m:ℚ)*(m:ℚ)*δ)):=by
  have:=mul_le_mul_of_nonneg_left o f.le
  rw[mul_add,show (N:ℚ)*((q₀:ℚ)*((W/wY:ℕ):ℚ)*(ΔV:ℚ)/(N:ℚ)) =
   (q₀:ℚ)*(ΔV:ℚ)*((W/wY:ℕ):ℚ) by field_simp[f.ne']] at this
  linarith
 have b:Fintype.card Idx=N:=BinaryIRSProfile.card_index
 have q: ∀ i:Idx,rankKerD (m-k i) (s-d)<=rankKerD m s:=fun i=>
  (u04 (s-d) (Nat.sub_le m (k i))).trans (uAHZ m (Nat.sub_le s d))
 have j: ∀ i:Idx,rankKerD (m-k i) (s-d)<=rankKerD m (s-d):=fun i=>
  u04 (s-d) (Nat.sub_le m (k i))
 have y:(∑ i:Idx,(rankKerD (m-k i) (s-d):ℚ))<=(N:ℚ)*(rankKerD m (s-d):ℚ):=by
  calc
   _ <= ∑ _i:Idx,(rankKerD m (s-d):ℚ):=Finset.sum_le_sum fun i _=> by exact_mod_cast j i
   _=(Fintype.card Idx:ℚ)*(rankKerD m (s-d):ℚ):=by simp
   _=(N:ℚ)*(rankKerD m (s-d):ℚ):=by rw[b]
 have l:(∑ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ)) =
   (N:ℚ)*(rankKerD m s:ℚ) - ∑ i:Idx,(rankKerD (m-k i) (s-d):ℚ):=by
  have aj: ∀ i:Idx,((rankKerD m s-rankKerD (m-k i) (s-d):ℕ):ℚ) =
    (rankKerD m s:ℚ)-(rankKerD (m-k i) (s-d):ℚ):=fun i=> Nat.cast_sub (q i)
  simp_rw[aj,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,b]
 have ab:((Fintype.card Idx*rankKerD m s*(D_Z'+1)+q₀*ΔV*(W/wY):ℕ):ℚ) <
   ((ΔV*(D_Z'+1)+(∑ i:Idx,rankKerD (m-k i) (s-d))*(D_Z' - D_ZF+1):ℕ):ℚ):=by
  rw[b]
  push_cast
  rw[Nat.cast_sub g]
  have af:(0:ℚ)<=(D_ZF:ℚ):=Nat.cast_nonneg _
  have aq:=mul_le_mul_of_nonneg_right y af
  rw[l] at h2
  linarith
 exact ⟨D_Z',g,ac,t,by exact_mod_cast ab⟩
lemma uAqG
  (u₀ u₁:Idx->Fld) {d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen:ℕ}(am:checkPrice d m s cHiNum cHiDen δNum δDen q₀=true)(aj:q₀=1\/q₀=2)(ap:1<=d)(y:d<=s)(hm:0 < m)(v:0<cHiDen)(t:0<δNum)(r:0<δDen)(af:d*(wY-1)<=W_F)(n:(W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ))(c:KerDIdx wY W_F d->Polynomial Fld)(x:Irreducible (liftCRat (∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1)))(g:(∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1).natDegree=d)(l:wdeg wY (∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1)=W_F)(o:wYZ q₀ (∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1)<=D_ZF)(k:Idx->ℕ)(h: ∀ i:Idx,
   let f:=∑ e:KerDIdx wY W_F d,locC (c e)*udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
   twOrdGE f (k i)/\(k i < m -> ∃ p q,p+q=k i/\twCoeff f p q≠0))
  (hsurp:(δNum:ℚ)/(δDen:ℚ) <
   vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ d m s (k i))/(N:ℚ))
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hFvan: ∀ z∈S,evalContact (ubu (∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1) z) (P z)=0)
  (hcard: ∀ z∈S,A<=(Az z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hbad: ∀ z∈S,ufs u₀ u₁ (Az z))
  (hDZ:D_ZF<=(u8m d)):
  (S.card:ℚ)<=(priceLimit d:ℚ):=by
 let Fpoly:ContactPoly (Polynomial Fld):=∑ e:KerDIdx wY W_F d,cC (c e)*ucS e.1
 have al:Fpoly≠0:=by
  intro h0;exact x.ne_zero (by change liftCRat Fpoly=0;rw[h0,map_zero])
 let b:Idx->ℕ:=fun i=> min (k i) m
 have ah: ∀ i,rankDiffQ d m s (b i)=rankDiffQ d m s (k i):=by
  intro i;unfold rankDiffQ b
  have:m-min (k i) m=m-k i:=by omega
  rw[this]
 have ac:(δNum:ℚ)/(δDen:ℚ) <
   vquotLbQ d m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ d m s (b i))/(N:ℚ):=by
  simpa only [ah] using hsurp
 obtain ⟨D_Z',hDZ_le,hqW_le,hDZ'_le,hsurp_int⟩:=
  choose_DZ'_surplus d m s W_F D_ZF q₀ cHiNum cHiDen δNum δDen hm y v t r n b ac
 have ai: ∀ i:Idx,(linePow u₀ u₁ q₀ i).natDegree<=q₀:=by
  intro i;unfold linePow
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by simp)
 have ab: ∀ i:Idx,
   let f:=∑ e:KerDIdx wY W_F d,locC (c e)*udF (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q₀ i) e.1
   b i<=m/\(b i < m->twOrdGE f (b i)/\∃ p q,p+q=b i/\twCoeff f p q≠0):=by
  intro i;dsimp only[b]
  refine ⟨Nat.min_le_right _ _,fun hlt=> ?_⟩
  have aa:k i < m:=by omega
  have aq:min (k i) m=k i:=Nat.min_eq_left aa.le;rw[aq];exact ⟨(h i).1,(h i).2 aa⟩
 obtain ⟨G,hGne,_,hGdeg,hGwdeg,_,hGZ,hndvd,hGvan,_,_,_,_⟩:=
  uAeB BinaryIRSProfile.domain (linePow u₀ u₁ q₀)
   (by norm_num[wY]) y hDZ_le hqW_le ai c o al g l b ab hsurp_int
 let Φ:Polynomial (Polynomial (Polynomial Fld)):=Polynomial.resultant Fpoly G d s;have ak:Φ≠0:=uABr Fpoly G d s x g ap hGdeg hGne hndvd;have ad:W_F<=ceilDivNat (cHiNum*wY) cHiDen:=uBQJ v n
 have ae:ucT.Weighted.ubm Φ wY <=
   d*(2*A*m-1)+s*(W_F-d*(wY-1)):=
  uu4 Fpoly G wY W_F (2*A*m-1) d s (le_of_eq l) hGwdeg af
 have hWΦ:ucT.Weighted.ubm Φ wY <=
   d*(2*A*m-1)+s*(ceilDivNat (cHiNum*wY) cHiDen-d*(wY-1)):=
  ae.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right ad _)) _)
 have hB:Φ.natDegree <=
   (d*(2*A*m-1)+s*(ceilDivNat (cHiNum*wY) cHiDen-d*(wY-1)))/wY:=
  (uAVb Φ wY (by norm_num[wY])).trans (Nat.div_le_div_right hWΦ)
 have hH: ∀ j a,((Φ.coeff j).coeff a).natDegree<=d*D_Z'+s*D_ZF:=
  uAEf Fpoly G d s D_ZF D_Z' (unG o) hGZ
 have ag: ∀ z∈S,triEval Φ z (P z)=0:=by
  intro z hz
  have an:evalContact (ubu G z) (P z)=0:=by
   refine hGvan A (by norm_num[A];omega) z (P z) (hP z hz) (Az z) (hcard z hz) (fun i hi=> ?_) (hFvan z hz)
   rw[(hmatch z hz i).mp hi];simp[linePow];ring
  exact uxP Fpoly G d s (le_of_eq g) hGdeg (by omega) z (P z) (hFvan z hz) an
 have w:(D_ZF:ℚ)<=((u8m d:ℕ):ℚ):=by exact_mod_cast hDZ
 have ht:(D_Z':ℚ)<=(auxiliaryHeight d m s cHiNum cHiDen δNum δDen q₀:ℚ):=by
  refine hDZ'_le.trans ?_;unfold auxiliaryHeight interpolationWeight;simp only[uD06,u8M];rw[Nat.cast_max];apply max_le_max
  .push_cast
   exact add_le_add w le_rfl
  .refine (add_le_add ?_ (le_rfl:(1:ℚ)<=1)).trans (uBXA _ _ _ _ _ _ _ _ hm t r)
   apply div_le_div_of_nonneg_right _ (by positivity)
   exact add_le_add (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)) le_rfl
 have ar:D_Z'<=auxiliaryHeight d m s cHiNum cHiDen δNum δDen q₀:=by exact_mod_cast ht
 have ao: ∀ j a,((Φ.coeff j).coeff a).natDegree <=
   d*auxiliaryHeight d m s cHiNum cHiDen δNum δDen q₀+s*(u8m d):=by
  intro j a;exact (hH j a).trans (Nat.add_le_add (Nat.mul_le_mul_left d ar) (Nat.mul_le_mul_left s hDZ))
 have hq:1<=q₀:=by rcases aj with rfl | rfl<;>decide
 exact (urM.un4 u₀ u₁ q₀ hq Φ _ _ ak hB ao S P Az
  hP ag hcard (fun z hz i hi=> (hmatch z hz i).mp hi) hbad).trans (uAri am).1
