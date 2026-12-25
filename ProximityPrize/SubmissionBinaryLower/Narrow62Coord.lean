import ProximityPrize.SubmissionBinaryLower.Narrow62Base
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
def coT62 : List BF64 := [elt 11514205241521327094, elt 13882058297921451800, elt 3523549151193694166, elt 17251925224209711922, elt 18424978675751467944, elt 2199721683974577723, elt 13937705101553825206]
def coV62 : List BF64 := [elt 8726280712008958303, elt 11029343062314147498, elt 17348851961250754092, elt 9917150692430176809, elt 7700410121209112377, elt 1108027264790146869]
def coW62 : List BF64 := [elt 17549120773025786521, elt 16448562884191515321, elt 6062244813411805756, elt 11220593152255590862, elt 8241460155509842265]
def coN62 : List BF64 := [elt 5416493476324243984, elt 8000060096150541630, elt 5900978283620214582, elt 12503627828839866642, elt 10759816446114113425, elt 11585814640840578162]
def coa62 : BF64 := elt 11677124383326883216
def cob62 : BF64 := elt 9576953425637492254
def coj62 : BF64 := elt 377910841720274611
def cok62 : List BF64 := [elt 14420655465752952238]
def com62 : BF64 := elt 1686471137281040391
def con62 : BF64 := elt 9846875927718274361
def coc62 : List BF64 := [elt 9365273550423700524, elt 12196315139988160447, elt 4351768033929145628, elt 13314419174675038603, elt 17020920402517488704, elt 1]
def cod62 : BF64 := elt 2050277389904451117
def cog62 : BF64 := elt 18073301694001084946
def coh62 : BF64 := elt 6602781286094946561
def cou62 : List BF64 := [elt 14507540657468855355, elt 9605351795903344506, elt 12650599774402462991, elt 6999958194050891920, elt 11585076597524068211, elt 5720810528518376241, elt 1]

private theorem rowT62 : sq low6 =
    plus (plus coT62 (scale coj62 low6)) (shift 8 cok62) := by decide +kernel
private theorem rowN62 : sq coT62 =
    plus (plus coN62 (scale com62 coT62)) (scale con62 low6) := by decide +kernel
private theorem rowV62 : high6 =
    plus (plus (plus coV62 (scale coa62 low6)) (scale cob62 coT62)) (shift 8 coc62) := by decide +kernel
private theorem rowW62 : sq high6 =
    plus (plus (plus (plus coW62 (scale coh62 coV62)) (scale cod62 low6))
      (scale cog62 coT62)) (shift 8 cou62) := by decide +kernel

variable {F : Type} [Field F] [CharP F 2] [IsAlgClosed F]
private theorem const256 (z:F) : ∃ q : F[X], C z = q^256 := by
  obtain ⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=256) (by decide)
  exact ⟨C q, by rw [← map_pow,e]⟩

theorem coordExplicit62 (η : BF64 →+* F) :
    let L:= linear η low6
    let R:=linear η high6
    ∃ T V W N a b j k m n c d g h u t : F[X],
    T.natDegree=64 ∧ V.natDegree=32 ∧ W.natDegree=16 ∧ N.natDegree≤32 ∧
    a≠0 ∧ b≠0 ∧ (d-a*h)≠0 ∧ a.natDegree=0 ∧ b.natDegree=0 ∧ d.natDegree=0 ∧
    g.natDegree=0 ∧ h.natDegree=0 ∧ (∃x,a=x^256) ∧ (∃x,b=x^256) ∧
    (∃x,j=x^256) ∧ (∃x,k=x^256) ∧ (∃x,m=x^256) ∧ (∃x,n=x^256) ∧
    (∃x,c=x^256) ∧ (∃x,d=x^256) ∧ (∃x,g=x^256) ∧ (∃x,h=x^256) ∧
    (∃x,u=x^256) ∧ (∃x,t=x^256) ∧
    L^2 = T + j*L + k ∧ T^2 = N + m*T+n*L+t ∧
    R= V + a*L+b*T+c ∧ R^2= W+h*V+d*L+g*T+u ∧
    T=linear η coT62 ∧
    V=linear η coV62 ∧
    W=linear η coW62 ∧
    N=linear η coN62 ∧
    a=C (η coa62) ∧
    b=C (η cob62) ∧
    j=C (η coj62) ∧
    k=(linear η cok62)^256 ∧
    m=C (η com62) ∧
    n=C (η con62) ∧
    c=(linear η coc62)^256 ∧
    d=C (η cod62) ∧
    g=C (η cog62) ∧
    h=C (η coh62) ∧
    u=(linear η cou62)^256 ∧
    t=0 := by
  let σ : BF64 →+* F[X] := C.comp η
  have nz {c : BF64} (n : c ≠ 0) : σ c ≠ 0 :=
    C_ne_zero.mpr ((map_ne_zero η).mpr n)
  refine ⟨linear η coT62, linear η coV62, linear η coW62, linear η coN62,
    σ coa62, σ cob62, σ coj62, (linear η cok62)^256, σ com62, σ con62,
    (linear η coc62)^256, σ cod62, σ cog62, σ coh62, (linear η cou62)^256, 0,
    linear_degree η coT62 6 (by decide) (by decide +kernel),
    linear_degree η coV62 5 (by decide) (by decide +kernel),
    linear_degree η coW62 4 (by decide) (by decide +kernel),
    linear_degree_le η coN62 5 (by decide),
    nz (by decide +kernel), nz (by decide +kernel), ?_,
    natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _,
    const256 _,const256 _,const256 _,⟨_,rfl⟩,const256 _,const256 _,⟨_,rfl⟩,
    const256 _,const256 _,const256 _,⟨_,rfl⟩,⟨0,by simp⟩,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [← map_mul,← map_sub]
    exact nz (by decide +kernel)
  · change (B6444Field.leval σ low6 Polynomial.X)^2 = _
    rw [← B6444Field.lsq,rowT62,B6444Field.lplus,B6444Field.lplus,B6444Field.lscale,B6444Field.lshift]
    rfl
  · change (B6444Field.leval σ coT62 Polynomial.X)^2 = _
    rw [← B6444Field.lsq,rowN62,B6444Field.lplus,B6444Field.lplus,B6444Field.lscale,B6444Field.lscale,add_zero]
    rfl
  · change B6444Field.leval σ high6 Polynomial.X = _
    rw [rowV62,B6444Field.lplus,B6444Field.lplus,B6444Field.lplus,B6444Field.lscale,B6444Field.lscale,B6444Field.lshift]
    rfl
  · change (B6444Field.leval σ high6 Polynomial.X)^2 = _
    rw [← B6444Field.lsq,rowW62,B6444Field.lplus,B6444Field.lplus,B6444Field.lplus,B6444Field.lplus,B6444Field.lscale,B6444Field.lscale,B6444Field.lscale,B6444Field.lshift]
    rfl

theorem coord62 (η : BF64 →+* F) :
    let L:= linear η low6
    let R:=linear η high6
    ∃ T V W N a b j k m n c d g h u t : F[X],
    T.natDegree=64 ∧ V.natDegree=32 ∧ W.natDegree=16 ∧ N.natDegree≤32 ∧
    a≠0 ∧ b≠0 ∧ (d-a*h)≠0 ∧ a.natDegree=0 ∧ b.natDegree=0 ∧ d.natDegree=0 ∧
    g.natDegree=0 ∧ h.natDegree=0 ∧ (∃x,a=x^256) ∧ (∃x,b=x^256) ∧
    (∃x,j=x^256) ∧ (∃x,k=x^256) ∧ (∃x,m=x^256) ∧ (∃x,n=x^256) ∧
    (∃x,c=x^256) ∧ (∃x,d=x^256) ∧ (∃x,g=x^256) ∧ (∃x,h=x^256) ∧
    (∃x,u=x^256) ∧ (∃x,t=x^256) ∧
    L^2 = T + j*L + k ∧ T^2 = N + m*T+n*L+t ∧
    R= V + a*L+b*T+c ∧ R^2= W+h*V+d*L+g*T+u := by
  obtain ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss,_⟩ := coordExplicit62 η
  exact ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
