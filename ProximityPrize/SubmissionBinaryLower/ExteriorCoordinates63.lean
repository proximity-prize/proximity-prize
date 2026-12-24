import ProximityPrize.SubmissionBinaryLower.ExteriorShift63
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Coordinates63
open Polynomial B6444Field B6407SeedResidue B6445Zero
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
def value (L:F[X]):F[X][X] →+* F[X]:=eval₂RingHom (iterateFrobenius F[X] 2 8) L
private theorem value_C (L a:F[X]):value L (C a)=a^256:=by
  unfold value
  rw[coe_eval₂RingHom,eval₂_C]
  rfl
private theorem value_X (L:F[X]):value L X=L:=by
  unfold value
  rw[coe_eval₂RingHom,eval₂_X]

def Fits (L:F[X]) (d:ℕ) (a:F[X]):Prop:=
  ∃ p:F[X][X],p.natDegree≤d ∧ value L p=a
variable {L a b:F[X]} {m n:ℕ}
theorem addF (p:Fits L n a) (q:Fits L n b):Fits L n (a+b):=by
  obtain ⟨u,ud,rfl⟩:=p
  obtain ⟨v,vd,rfl⟩:=q
  exact ⟨u+v,(natDegree_add_le _ _).trans (max_le ud vd),map_add ..⟩
theorem mulF (p:Fits L m a) (q:Fits L n b):Fits L (m+n) (a*b):=by
  obtain ⟨u,ud,rfl⟩:=p
  obtain ⟨v,vd,rfl⟩:=q
  exact ⟨u*v,natDegree_mul_le.trans (Nat.add_le_add ud vd),map_mul ..⟩
theorem widen (p:Fits L m a) (le:m≤n):Fits L n a:=by
  obtain ⟨u,ud,rfl⟩:=p
  exact ⟨u,ud.trans le,rfl⟩
private theorem powerF (L v:F[X]) (n:ℕ):Fits L n (v^256):=
  ⟨C v,by rw[natDegree_C];omega,value_C _ _⟩
theorem constF [IsAlgClosed F] (L:F[X]) (z:F) (n:ℕ):Fits L n (C z):=by
  obtain ⟨q,eq⟩:=IsAlgClosed.exists_pow_nat_eq z (n:=256) (by decide)
  have p:=powerF L (C q) n
  rwa[←map_pow,eq] at p
private theorem scaleF [IsAlgClosed F] (L:F[X]) (z:F) (i n:ℕ) (le:i≤n):
    Fits L n (C z*L^i):=by
  have t:Fits L i (L^i):=⟨X^i,by rw[natDegree_X_pow],by rw[map_pow,value_X]⟩
  exact widen (mulF (constF L z 0) t) (by omega)

def Good (L:F[X]) (n k:ℕ):Prop:=
  ∀ v:F[X][X],v.natDegree<n → k ∣ (value L v).natDegree ∧ (value L v=0 → v=0)

private theorem start (L:F[X]):Good L 1 256:=by
  intro v d
  obtain ⟨c,hc⟩:∃ c:F[X],v=C c:=⟨_,eq_C_of_natDegree_eq_zero (by omega)⟩
  rw[hc,value_C,natDegree_pow]
  exact ⟨dvd_mul_right _ _,fun h=>by rw[eq_zero_of_pow_eq_zero h,map_zero]⟩

private theorem extend {k:ℕ} (ok:Good L n (2*k)) (np:0<n) (kp:0<k)
    (q:F[X]) (fit:Fits L (n-1) q) (d:(L^n+q).natDegree=k):Good L (n+n) k:=by
  obtain ⟨p,dp,rfl⟩:=fit
  let T:=(X:F[X][X])^n+p
  have mon:T.Monic:=by
    apply monic_X_pow_add
    have bound:p.natDegree<n:=by omega
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr bound)
  have dt:T.natDegree=n:=by
    unfold T
    rw[natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_X_pow];omega),natDegree_X_pow]
  have tv:(value L T).natDegree=k:=by unfold T;rw[map_add,map_pow,value_X,d]
  have tn:value L T≠0:=by intro z;rw[z,natDegree_zero] at tv;omega
  intro v dv
  let a:=v %ₘ T
  let b:=v /ₘ T
  have da:a.natDegree<n:=by
    rw[←dt]
    exact natDegree_modByMonic_lt v mon (fun h=>by rw[h,natDegree_one] at dt;omega)
  have db:b.natDegree<n:=by unfold b;rw[natDegree_divByMonic v mon,dt];omega
  have eq:v=a+T*b:=(modByMonic_add_div v T).symm
  obtain ⟨ca,za⟩:=ok a da
  obtain ⟨cb,zb⟩:=ok b db
  have sa:=dvd_trans (dvd_mul_left k 2) ca
  have sb:=dvd_trans (dvd_mul_left k 2) cb
  have id:value L v=value L a+value L T*value L b:=by rw[eq,map_add,map_mul]
  by_cases bz:value L b=0
  · rw[bz,mul_zero,add_zero] at id
    rw[id]
    exact ⟨sa,fun h=>by rw[eq,za h,zb bz,mul_zero,add_zero]⟩
  have dj:(value L T*value L b).natDegree=k+(value L b).natDegree:=by rw[natDegree_mul tn bz,tv]
  have ne:(value L a).natDegree≠(value L T*value L b).natDegree:=by
    intro he
    rw[he,dj] at ca
    have bad:2*k∣k:=(Nat.dvd_add_iff_left cb).mpr ca
    exact (Nat.not_dvd_of_pos_of_lt kp (show k<2*k by omega)) bad
  have nz:value L v≠0:=by
    intro z
    have same:=eq_neg_of_add_eq_zero_left (id.symm.trans z)
    apply ne
    rw[same,natDegree_neg]
  refine ⟨?_,fun h=>(nz h).elim⟩
  rw[id]
  rcases lt_or_gt_of_ne ne with lo|hi
  · rw[natDegree_add_eq_right_of_natDegree_lt lo,dj]
    exact dvd_add (dvd_refl _) sb
  rw[natDegree_add_eq_left_of_natDegree_lt hi]
  exact sa

theorem fits_degree {n k:ℕ} {L z:F[X]} (ok:Good L (n+1) k) (p:Fits L n z):k∣z.natDegree:=by
  obtain ⟨u,du,rfl⟩:=p
  exact (ok u (by omega)).1

theorem fits_eight (L:F[X]) (w:Fin 8 → F[X]):Fits L 7 (Shift63.eight L w):=by
  refine ⟨∑ j,C (w j)*X^j.val,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
  unfold Shift63.eight
  rw[map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[map_mul,map_pow,value_C,value_X,mul_comm]
theorem zero_eight (ok:Good L 16 16) (w:Fin 8 → F[X]) (h:Shift63.eight L w=0):
    ∀ j,w j=0:=by
  let v:F[X][X]:=∑ j,C (w j)*X^j.val
  have bound:v.natDegree<16:=by
    apply Nat.lt_succ_iff.mpr
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
  have z:v=0:=by
    apply (ok v bound).2
    rw[←h]
    unfold v Shift63.eight
    rw[map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw[map_mul,map_pow,value_C,value_X,mul_comm]
  intro j
  have e:=congrArg (fun p:F[X][X]=>p.coeff j.val) z
  dsimp only [v] at e
  rw[finsetSum_coeff,Finset.sum_eq_single j] at e
  · simpa using e
  · intro i _ ij
    have ne:i.val≠j.val:=fun h=>ij (Fin.ext h)
    simp[coeff_C_mul_X_pow,ne,Ne.symm ne]
  · simp
private def vec0:List BF64:=[elt 11514205241521327094,elt 13882058297921451800,elt 3523549151193694166,elt 17251925224209711922,elt 18424978675751467944,elt 2199721683974577723,elt 13937705101553825206]
private def tail0:List BF64:=[elt 14420655465752952238]
private def c00:BF64:=elt 377910841720274611
private theorem row0: B6444Field.shift 1 low6 = plus vec0 (plus (scale c00 (B6444Field.shift 0 low6)) (B6444Field.shift 8 tail0)):=by decide +kernel
private def vec1:List BF64:=[elt 5416493476324243984,elt 8000060096150541630,elt 5900978283620214582,elt 12503627828839866642,elt 10759816446114113425,elt 11585814640840578162]
private def tail1:List BF64:=[elt 7048008634609328840,elt 8556972696170984457]
private def c10:BF64:=elt 7774605164913678064
private def c11:BF64:=elt 6259366365211246530
private theorem row1: B6444Field.shift 2 low6 = plus vec1 (plus (scale c10 (B6444Field.shift 0 low6)) (plus (scale c11 (B6444Field.shift 1 low6)) (B6444Field.shift 8 tail1))):=by decide +kernel
private def vec2:List BF64:=[elt 4396103948807705759,elt 11633079997705467418,elt 10262675492946651589,elt 18007914455893708085,elt 18301474935576762099]
private def tail2:List BF64:=[elt 15910054478559230834,elt 1590158684210959784,elt 9790303672268925674]
private def c20:BF64:=elt 10132416023972786361
private def c21:BF64:=elt 1036062459963973569
private def c22:BF64:=elt 10001924629959441146
private theorem row2: B6444Field.shift 3 low6 = plus vec2 (plus (scale c20 (B6444Field.shift 0 low6)) (plus (scale c21 (B6444Field.shift 1 low6)) (plus (scale c22 (B6444Field.shift 2 low6)) (B6444Field.shift 8 tail2)))):=by decide +kernel
private def vec3:List BF64:=[elt 18045149021752732731,elt 6397779716405521624,elt 13648752906561413988,elt 3957800561991709319]
private def tail3:List BF64:=[elt 4839377002363750645,elt 7680432694807032337,elt 8055975869415808865,elt 13314419174675038603,elt 17020920402517488704,elt 1]
private def c30:BF64:=elt 7972721617725031597
private def c31:BF64:=elt 9411520668563297569
private def c32:BF64:=elt 12037171060693409634
private def c33:BF64:=elt 14558315078955598860
private theorem row3: B6444Field.shift 0 high6 = plus vec3 (plus (scale c30 (B6444Field.shift 0 low6)) (plus (scale c31 (B6444Field.shift 1 low6)) (plus (scale c32 (B6444Field.shift 2 low6)) (plus (scale c33 (B6444Field.shift 3 low6)) (B6444Field.shift 8 tail3))))):=by decide +kernel
private def vec4:List BF64:=[elt 9715298225230865715,elt 16285567104681811518,elt 18015495083321578972]
private def tail4:List BF64:=[elt 5772192699981013471,elt 1843683403398630373,elt 9099424933673368598,elt 6999958194050891920,elt 11585076597524068211,elt 5720810528518376241,elt 1]
private def c40:BF64:=elt 15830026126006779934
private def c41:BF64:=elt 10863565609936813574
private def c42:BF64:=elt 4834418929518052313
private def c43:BF64:=elt 5207199917835125046
private def c44:BF64:=elt 720432455561843761
private theorem row4: B6444Field.shift 1 high6 = plus (plus vec4 (scale c44 vec3)) (plus (scale c40 (B6444Field.shift 0 low6)) (plus (scale c41 (B6444Field.shift 1 low6)) (plus (scale c42 (B6444Field.shift 2 low6)) (plus (scale c43 (B6444Field.shift 3 low6)) (B6444Field.shift 8 tail4))))):=by decide +kernel
private def vec5:List BF64:=[elt 17069065899490894092,elt 12628284154035828841]
private def vec6:List BF64:=[elt 8902061951590987769]
private theorem row5: plus (plus vec4 (B6444Field.shift 1 vec5)) (scale c44 vec5) =
  vec6 ++ List.replicate 2 0:=by decide +kernel

theorem degree32 [IsAlgClosed F] (η:BF64 →+* F):
    ∃ T:F[X],Fits (linear η low6) 4 T ∧ T.natDegree=32:=by
  have h1:(linear η low6)^(2^2)=linear η vec1+(C (η c10)*(linear η low6)^(2^0)+(C (η c11)*(linear η low6)^(2^1)+((linear η tail1)^256))):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row1
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z1:=C (η c10)*(linear η low6)^(2^0)+(C (η c11)*(linear η low6)^(2^1)+((linear η tail1)^256))
  have fit1:Fits (linear η low6) 3 z1:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _))
  have d1:(linear η vec1).natDegree=32:=linear_degree η vec1 5 (by decide) (by decide +kernel)
  have top1:((linear η low6)^4+z1).natDegree=32:=by
    change ((linear η low6)^(2^2)+z1).natDegree=_
    rw[h1]
    change (linear η vec1+z1+z1).natDegree=_
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,d1]
  have power:Fits (linear η low6) 4 ((linear η low6)^4):=
    ⟨X^4,by rw[natDegree_X_pow],by rw[map_pow,value_X]⟩
  exact ⟨_,addF power (widen fit1 (by decide)),top1⟩

theorem data63 [IsAlgClosed F] (η:BF64 →+* F):
    Good (linear η low6) 16 16 ∧
    ∃ (V W Zₓ U:F[X]),∃ z:F,
       V.natDegree=8 ∧ W.natDegree=4 ∧ Fits (linear η low6) 8 Zₓ ∧ Fits (linear η low6) 8 U ∧
       linear η high6=V+Zₓ ∧ (linear η high6)^2=W+C z*V+U ∧
       ∃ q:F[X],q.natDegree=2 ∧ (W+q^2+C z*q).natDegree=1:=by
  have h0:(linear η low6)^(2^1)=linear η vec0+(C (η c00)*(linear η low6)^(2^0)+((linear η tail0)^256)):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row0
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z0:=C (η c00)*(linear η low6)^(2^0)+((linear η tail0)^256)
  have fit0:Fits (linear η low6) 1 z0:=addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _)
  have d0:(linear η vec0).natDegree=64:=linear_degree η vec0 6 (by decide) (by decide +kernel)
  have top0:((linear η low6)^2+z0).natDegree=64:=by
    change ((linear η low6)^(2^1)+z0).natDegree=_
    rw[h0]
    change (linear η vec0+z0+z0).natDegree=_
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,d0]
  have h1:(linear η low6)^(2^2)=linear η vec1+(C (η c10)*(linear η low6)^(2^0)+(C (η c11)*(linear η low6)^(2^1)+((linear η tail1)^256))):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row1
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z1:=C (η c10)*(linear η low6)^(2^0)+(C (η c11)*(linear η low6)^(2^1)+((linear η tail1)^256))
  have fit1:Fits (linear η low6) 3 z1:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _))
  have d1:(linear η vec1).natDegree=32:=linear_degree η vec1 5 (by decide) (by decide +kernel)
  have top1:((linear η low6)^4+z1).natDegree=32:=by
    change ((linear η low6)^(2^2)+z1).natDegree=_
    rw[h1]
    change (linear η vec1+z1+z1).natDegree=_
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,d1]
  have h2:(linear η low6)^(2^3)=linear η vec2+(C (η c20)*(linear η low6)^(2^0)+(C (η c21)*(linear η low6)^(2^1)+(C (η c22)*(linear η low6)^(2^2)+((linear η tail2)^256)))):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row2
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z2:=C (η c20)*(linear η low6)^(2^0)+(C (η c21)*(linear η low6)^(2^1)+(C (η c22)*(linear η low6)^(2^2)+((linear η tail2)^256)))
  have fit2:Fits (linear η low6) 7 z2:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _)))
  have d2:(linear η vec2).natDegree=16:=linear_degree η vec2 4 (by decide) (by decide +kernel)
  have top2:((linear η low6)^8+z2).natDegree=16:=by
    change ((linear η low6)^(2^3)+z2).natDegree=_
    rw[h2]
    change (linear η vec2+z2+z2).natDegree=_
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,d2]
  have h3:(linear η high6)^(2^0)=linear η vec3+(C (η c30)*(linear η low6)^(2^0)+(C (η c31)*(linear η low6)^(2^1)+(C (η c32)*(linear η low6)^(2^2)+(C (η c33)*(linear η low6)^(2^3)+((linear η tail3)^256))))):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row3
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z3:=C (η c30)*(linear η low6)^(2^0)+(C (η c31)*(linear η low6)^(2^1)+(C (η c32)*(linear η low6)^(2^2)+(C (η c33)*(linear η low6)^(2^3)+((linear η tail3)^256))))
  have fit3:Fits (linear η low6) 8 z3:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _))))
  have d3:(linear η vec3).natDegree=8:=linear_degree η vec3 3 (by decide) (by decide +kernel)
  have h4:(linear η high6)^(2^1)=(linear η vec4+C (η c44)*linear η vec3)+(C (η c40)*(linear η low6)^(2^0)+(C (η c41)*(linear η low6)^(2^1)+(C (η c42)*(linear η low6)^(2^2)+(C (η c43)*(linear η low6)^(2^3)+((linear η tail4)^256))))):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row4
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z4:=C (η c40)*(linear η low6)^(2^0)+(C (η c41)*(linear η low6)^(2^1)+(C (η c42)*(linear η low6)^(2^2)+(C (η c43)*(linear η low6)^(2^3)+((linear η tail4)^256))))
  have fit4:Fits (linear η low6) 8 z4:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _))))
  have d4:(linear η vec4).natDegree=4:=linear_degree η vec4 2 (by decide) (by decide +kernel)
  have first:Good (linear η low6) 2 128:=by
    have hl:(linear η low6).natDegree=128:=linear_degree η low6 7 (by decide) (by decide +kernel)
    apply extend (k:=128) (start (linear η low6)) (by decide) (by decide) 0
    · exact ⟨0,by simp,by simp⟩
    simpa using hl
  have second:Good (linear η low6) 4 64:=extend (k:=64) first (by decide) (by decide) _ fit0 top0
  have third:Good (linear η low6) 8 32:=extend (k:=32) second (by decide) (by decide) _ fit1 top1
  have fourth:Good (linear η low6) 16 16:=extend (k:=16) third (by decide) (by decide) _ fit2 top2
  have d5:(linear η vec5).natDegree=2:=linear_degree η vec5 1 (by decide) (by decide +kernel)
  have d6:(linear η vec6).natDegree=1:=linear_degree η vec6 0 (by decide) (by decide +kernel)
  have row:linear η vec4+(linear η vec5)^2+C (η c44)*linear η vec5=linear η vec6:=by
    have e:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row5
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,B6444Field.lappend,
      RingHom.comp_apply] at e
    exact e
  exact ⟨fourth,linear η vec3,linear η vec4,z3,z4,η c44,d3,d4,fit3,fit4,
    by simpa [z3] using h3,h4,linear η vec5,d5,by rw[row,d6]⟩

private def vec7:List BF64:=[elt 3091713056621016551,elt 5595224957888981879]
private def tail7:List BF64:=[elt 11452239966341087548,elt 58855729140384863,elt 12898681726405531002]
private def c70:BF64:=elt 17314980335445191737
private def c71:BF64:=elt 13324357926116672501
private def c72:BF64:=elt 10871738472924003448
private def c73:BF64:=elt 5623954716859065610
private def c74:BF64:=elt 14974856384275631944
private def c75:BF64:=elt 15334634635512035439
private theorem row7:
    B6444Field.shift 0 Narrow61.top61 ++ List.replicate 5 0 = plus (plus (plus vec7 (scale c74 vec3)) (scale c75 vec4)) (plus (scale c70 (B6444Field.shift 0 low6)) (plus (scale c71 (B6444Field.shift 1 low6)) (plus (scale c72 (B6444Field.shift 2 low6)) (plus (scale c73 (B6444Field.shift 3 low6)) (B6444Field.shift 8 tail7))))):=by decide +kernel
private def vec8:List BF64:=[elt 14965971542285205042]
private def tail8:List BF64:=[elt 310447990360623492,elt 15330009521169001022,elt 7752645692283236712]
private def c80:BF64:=elt 17193689280844983962
private def c81:BF64:=elt 9530644298475519661
private def c82:BF64:=elt 17166252736699297791
private def c83:BF64:=elt 17998006507757425986
private def c84:BF64:=elt 2100290358187332950
private def c85:BF64:=elt 14450904238257432420
private def c86:BF64:=elt 5047036534276435351
private theorem row8:
    B6444Field.shift 1 Narrow61.top61 ++ List.replicate 4 0 = plus (plus (plus (plus vec8 (scale c84 vec3)) (scale c85 vec4)) (scale c86 vec7)) (plus (scale c80 (B6444Field.shift 0 low6)) (plus (scale c81 (B6444Field.shift 1 low6)) (plus (scale c82 (B6444Field.shift 2 low6)) (plus (scale c83 (B6444Field.shift 3 low6)) (B6444Field.shift 8 tail8))))):=by decide +kernel

theorem four_rows [IsAlgClosed F] (η:BF64 →+* F):
    ∃ (V W Yₓ T U₀ U₁ U₂ U₃:F[X]),∃ (c₁ c₂ c₃ c₄ c₅ c₆:F),
    V.natDegree=8 ∧ W.natDegree=4 ∧ Yₓ.natDegree=2 ∧ T.natDegree=1 ∧
    Fits (linear η low6) 8 U₀ ∧ Fits (linear η low6) 8 U₁ ∧
    Fits (linear η low6) 8 U₂ ∧ Fits (linear η low6) 8 U₃ ∧
    linear η high6=V+U₀ ∧ (linear η high6)^2=W+C c₁*V+U₁ ∧
    linear η Narrow61.top61=Yₓ+C c₂*V+C c₃*W+U₂ ∧
    (linear η Narrow61.top61)^2=T+C c₄*V+C c₅*W+C c₆*Yₓ+U₃:=by
  have h3:(linear η high6)^(2^0)=linear η vec3+(C (η c30)*(linear η low6)^(2^0)+(C (η c31)*(linear η low6)^(2^1)+(C (η c32)*(linear η low6)^(2^2)+(C (η c33)*(linear η low6)^(2^3)+((linear η tail3)^256))))):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row3
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z3:=C (η c30)*(linear η low6)^(2^0)+(C (η c31)*(linear η low6)^(2^1)+(C (η c32)*(linear η low6)^(2^2)+(C (η c33)*(linear η low6)^(2^3)+((linear η tail3)^256))))
  have fit3:Fits (linear η low6) 8 z3:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _))))
  have d3:(linear η vec3).natDegree=8:=linear_degree η vec3 3 (by decide) (by decide +kernel)
  have h4:(linear η high6)^(2^1)=(linear η vec4+C (η c44)*linear η vec3)+(C (η c40)*(linear η low6)^(2^0)+(C (η c41)*(linear η low6)^(2^1)+(C (η c42)*(linear η low6)^(2^2)+(C (η c43)*(linear η low6)^(2^3)+((linear η tail4)^256))))):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row4
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z4:=C (η c40)*(linear η low6)^(2^0)+(C (η c41)*(linear η low6)^(2^1)+(C (η c42)*(linear η low6)^(2^2)+(C (η c43)*(linear η low6)^(2^3)+((linear η tail4)^256))))
  have fit4:Fits (linear η low6) 8 z4:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _))))
  have d4:(linear η vec4).natDegree=4:=linear_degree η vec4 2 (by decide) (by decide +kernel)
  let z7:=C (η c70)*(linear η low6)^(2^0)+(C (η c71)*(linear η low6)^(2^1)+(C (η c72)*(linear η low6)^(2^2)+(C (η c73)*(linear η low6)^(2^3)+((linear η tail7)^256))))
  have h7:(linear η Narrow61.top61)^(2^0)=linear η vec7+C (η c74)*linear η vec3+C (η c75)*linear η vec4+z7:=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row7
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,B6444Field.lappend,RingHom.comp_apply] at eq
    exact eq
  have fit7:Fits (linear η low6) 8 z7:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _))))
  have d7:(linear η vec7).natDegree=2:=linear_degree η vec7 1 (by decide) (by decide +kernel)
  let z8:=C (η c80)*(linear η low6)^(2^0)+(C (η c81)*(linear η low6)^(2^1)+(C (η c82)*(linear η low6)^(2^2)+(C (η c83)*(linear η low6)^(2^3)+((linear η tail8)^256))))
  have h8:(linear η Narrow61.top61)^(2^1)=linear η vec8+C (η c84)*linear η vec3+C (η c85)*linear η vec4+C (η c86)*linear η vec7+z8:=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row8
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,B6444Field.lappend,RingHom.comp_apply] at eq
    exact eq
  have fit8:Fits (linear η low6) 8 z8:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _))))
  have d8:(linear η vec8).natDegree=1:=linear_degree η vec8 0 (by decide) (by decide +kernel)
  exact ⟨linear η vec3,linear η vec4,linear η vec7,linear η vec8,z3,z4,z7,z8,
    η c44,η c74,η c75,η c84,η c85,η c86,d3,d4,d7,d8,
    fit3,fit4,fit7,fit8,by simpa [z3] using h3,h4,by simpa using h7,h8⟩

def Pivot (L:F[X]) (d:ℕ):Prop:=∃ t:F[X],t.natDegree=d ∧ Sparse t ∧ Fits L 8 t

theorem pivots [IsAlgClosed F] (η:BF64 →+* F):
    Pivot (linear η low6) 256 ∧ Pivot (linear η low6) 128 ∧
    Pivot (linear η low6) 64 ∧ Pivot (linear η low6) 32 ∧ Pivot (linear η low6) 16:=by
  have h0:(linear η low6)^(2^1)=linear η vec0+(C (η c00)*(linear η low6)^(2^0)+((linear η tail0)^256)):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row0
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z0:=C (η c00)*(linear η low6)^(2^0)+((linear η tail0)^256)
  have fit0:Fits (linear η low6) 1 z0:=addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _)
  have d0:(linear η vec0).natDegree=64:=linear_degree η vec0 6 (by decide) (by decide +kernel)
  have top0:((linear η low6)^2+z0).natDegree=64:=by
    change ((linear η low6)^(2^1)+z0).natDegree=_
    rw[h0]
    change (linear η vec0+z0+z0).natDegree=_
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,d0]
  have h1:(linear η low6)^(2^2)=linear η vec1+(C (η c10)*(linear η low6)^(2^0)+(C (η c11)*(linear η low6)^(2^1)+((linear η tail1)^256))):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row1
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z1:=C (η c10)*(linear η low6)^(2^0)+(C (η c11)*(linear η low6)^(2^1)+((linear η tail1)^256))
  have fit1:Fits (linear η low6) 3 z1:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _))
  have d1:(linear η vec1).natDegree=32:=linear_degree η vec1 5 (by decide) (by decide +kernel)
  have top1:((linear η low6)^4+z1).natDegree=32:=by
    change ((linear η low6)^(2^2)+z1).natDegree=_
    rw[h1]
    change (linear η vec1+z1+z1).natDegree=_
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,d1]
  have h2:(linear η low6)^(2^3)=linear η vec2+(C (η c20)*(linear η low6)^(2^0)+(C (η c21)*(linear η low6)^(2^1)+(C (η c22)*(linear η low6)^(2^2)+((linear η tail2)^256)))):=by
    have eq:=congrArg (fun xs=>B6444Field.leval (C.comp η) xs (X:F[X])) row2
    simp only [B6444Field.lplus,B6444Field.lscale,B6444Field.lshift,RingHom.comp_apply] at eq
    exact eq
  let z2:=C (η c20)*(linear η low6)^(2^0)+(C (η c21)*(linear η low6)^(2^1)+(C (η c22)*(linear η low6)^(2^2)+((linear η tail2)^256)))
  have fit2:Fits (linear η low6) 7 z2:=addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (addF (scaleF _ _ _ _ (by decide)) (powerF _ _ _)))
  have d2:(linear η vec2).natDegree=16:=linear_degree η vec2 4 (by decide) (by decide +kernel)
  have top2:((linear η low6)^8+z2).natDegree=16:=by
    change ((linear η low6)^(2^3)+z2).natDegree=_
    rw[h2]
    change (linear η vec2+z2+z2).natDegree=_
    rw[add_assoc,CharTwo.add_self_eq_zero,add_zero,d2]
  have power (n:ℕ) (le:n≤8):Fits (linear η low6) 8 ((linear η low6)^n):=
    ⟨X^n,by rw[natDegree_X_pow];exact le,by rw[map_pow,value_X]⟩
  have sx:Sparse (X:F[X]):=sparse_small (by rw[natDegree_X];decide)
  refine ⟨⟨X^256,by rw[natDegree_X_pow],sx.twist 8,powerF _ _ _⟩,?_,?_,?_,?_⟩
  · refine ⟨linear η low6,linear_degree η low6 7 (by decide) (by decide +kernel),sparse_linear _ _,?_⟩
    simpa using power 1 (by decide)
  · refine ⟨linear η vec0,d0,sparse_linear _ _,?_⟩
    have r:=addF (power 2 (by decide)) (widen fit0 (by decide))
    change Fits (linear η low6) 8 ((linear η low6)^(2^1)+z0) at r
    rw[h0] at r
    change Fits (linear η low6) 8 (linear η vec0+z0+z0) at r
    rwa[add_assoc,CharTwo.add_self_eq_zero,add_zero] at r
  · refine ⟨linear η vec1,d1,sparse_linear _ _,?_⟩
    have r:=addF (power 4 (by decide)) (widen fit1 (by decide))
    change Fits (linear η low6) 8 ((linear η low6)^(2^2)+z1) at r
    rw[h1] at r
    change Fits (linear η low6) 8 (linear η vec1+z1+z1) at r
    rwa[add_assoc,CharTwo.add_self_eq_zero,add_zero] at r
  · refine ⟨linear η vec2,d2,sparse_linear _ _,?_⟩
    have r:=addF (power 8 (by decide)) (widen fit2 (by decide))
    change Fits (linear η low6) 8 ((linear η low6)^(2^3)+z2) at r
    rw[h2] at r
    change Fits (linear η low6) 8 (linear η vec2+z2+z2) at r
    rwa[add_assoc,CharTwo.add_self_eq_zero,add_zero] at r
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Coordinates63
