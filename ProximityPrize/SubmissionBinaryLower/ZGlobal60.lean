import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.BinPack40
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.BinPack38
import ProximityPrize.SubmissionBinaryLower.BinPack36
set_option linter.all false
set_option Elab.async false
section
section UnitNarrow62Coord
section EarlierProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial
open scoped BigOperators Classical
variable {F : Type} [Field F]

theorem u2Q [CharP F 2] {a b : F[X]} (h : ∃ x : F[X], a = x^256)
    (g : ∃ y : F[X], b = y^256) : ∃ z : F[X], a+b = z^256 := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := g
  exact ⟨x+y, by rw [show (256 : ℕ) = 2^8 by decide, add_pow_char_pow _ _ 2]⟩

theorem uAiU [CharP F 2] {a b : F[X]} (h : ∃ x : F[X], a = x^256)
    (g : ∃ y : F[X], b = y^256) : ∃ z : F[X], a*b = z^256 := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := g
  exact ⟨x*y, by rw [mul_pow]⟩

theorem uCOC {ι : Type} [Fintype ι] (w P : ι → F[X])
    (nn : ∀ j, P j ≠ 0)
    (sep : Function.Injective (fun j => (P j).natDegree % 256))
    (eq : (∑ j, (w j)^256*P j) = 0) : ∀ j, w j = 0 := by
  classical
  intro k
  by_contra n
  have ne : (Finset.univ.filter (fun i => w i ≠ 0)).Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  let deg := fun i => ((w i)^256 * P i).natDegree
  have md (i : ι) (h : w i ≠ 0) : deg i % 256 = (P i).natDegree % 256 := by
    unfold deg
    rw [natDegree_mul (pow_ne_zero _ h) (nn i), natDegree_pow]
    omega
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image _ deg ne
  have wi := (Finset.mem_filter.mp hi).2
  have e := congrArg (fun f : F[X] => f.coeff (deg i)) eq
  rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
  · exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 256 wi) (nn i))) e
  · intro j _ hji
    by_cases wj : w j = 0
    · simp [wj]
    apply coeff_eq_zero_of_natDegree_lt
    have le := top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)
    apply lt_of_le_of_ne le
    intro same
    exact hji (sep (by dsimp only; rw [← md j wj, ← md i wi,same]))
  · simp

set_option maxHeartbeats 1000000 in
theorem indep9 (a b c d e f g h i A B C D E G H J K:F[X])
    (nn: A≠0 ∧ B≠0 ∧ C≠0 ∧ D≠0 ∧ E≠0 ∧ G≠0 ∧ H≠0 ∧ J≠0 ∧ K≠0)
    (sep:Function.Injective (fun j:Fin 9 =>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))
    (eq:a^256*A+b^256*B+c^256*C+d^256*D+e^256*E+f^256*G+g^256*H+h^256*J+i^256*K=0):
    a=0∧b=0∧c=0∧d=0∧e=0∧f=0∧g=0∧h=0∧i=0 := by
  let P : Fin 9 → F[X] := ![A,B,C,D,E,G,H,J,K]
  let w : Fin 9 → F[X] := ![a,b,c,d,e,f,g,h,i]
  have nonzero : ∀ j, P j ≠ 0 := by
    simp [P,Fin.forall_fin_succ]
    exact nn
  have distinct : Function.Injective (fun j => (P j).natDegree % 256) := by
    have ident : (fun j => (P j).natDegree % 256) =
        (fun j:Fin 9 => ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,
          G.natDegree,H.natDegree,J.natDegree,K.natDegree] j %256) := by
      funext j
      fin_cases j <;> rfl
    rw [ident]
    exact sep
  have total : (∑ j, (w j)^256*P j) = 0 := by
    simpa [Fin.sum_univ_succ,w,P,add_assoc] using eq
  have h0 := uCOC w P nonzero distinct total
  exact ⟨h0 0,h0 1,h0 2,h0 3,h0 4,h0 5,h0 6,h0 7,h0 8⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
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
private theorem u34 (z:F) : ∃ q : F[X], C z = q^256 := by
  obtain ⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq z (n:=256) (by decide)
  exact ⟨C q, by rw [← map_pow,e]⟩

theorem uASq (η : BF64 →+* F) :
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
    udv η coT62 6 (by decide) (by decide +kernel),
    udv η coV62 5 (by decide) (by decide +kernel),
    udv η coW62 4 (by decide) (by decide +kernel),
    ujC η coN62 5 (by decide),
    nz (by decide +kernel), nz (by decide +kernel), ?_,
    natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _, natDegree_C _,
    u34 _,u34 _,u34 _,⟨_,rfl⟩,u34 _,u34 _,⟨_,rfl⟩,
    u34 _,u34 _,u34 _,⟨_,rfl⟩,⟨0,by simp⟩,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [← map_mul,← map_sub]
    exact nz (by decide +kernel)
  · change (ucw.leval σ low6 Polynomial.X)^2 = _
    rw [← ucw.lsq,rowT62,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lshift]
    rfl
  · change (ucw.leval σ coT62 Polynomial.X)^2 = _
    rw [← ucw.lsq,rowN62,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,add_zero]
    rfl
  · change ucw.leval σ high6 Polynomial.X = _
    rw [rowV62,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift]
    rfl
  · change (ucw.leval σ high6 Polynomial.X)^2 = _
    rw [← ucw.lsq,rowW62,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lscale,ucw.lshift]
    rfl

theorem uBhp (η : BF64 →+* F) :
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
  obtain ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss,_⟩ := uASq η
  exact ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Coord

section UnitNarrow62Grid
set_option maxRecDepth 9200
set_option maxHeartbeats 3200000
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]

def udn (a : F[X]) := ∃ z : F[X], a = z^256
private theorem udn.add {a b : F[X]} (u:udn a) (v:udn b) : udn (a+b) :=
  u2Q u v
private theorem udn.sub {a b : F[X]} (u:udn a) (v:udn b) : udn (a-b) := by
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  exact u.add v
private theorem udn.mul {a b : F[X]} (u:udn a) (v:udn b) : udn (a*b) :=
  uAiU u v
private theorem udn.pow (a : F[X]) : udn (a^256) := ⟨a,rfl⟩

private theorem uAz8 {a b c d e f g h i : F[X]}
    (pa:udn a) (pb:udn b) (pc:udn c) (pd:udn d) (pe:udn e)
    (pf:udn f) (pg:udn g) (ph:udn h) (pi:udn i)
    (A B C D E G H J K:F[X])
    (nn: A≠0 ∧ B≠0 ∧ C≠0 ∧ D≠0 ∧ E≠0 ∧ G≠0 ∧ H≠0 ∧ J≠0 ∧ K≠0)
    (sep:Function.Injective (fun j:Fin 9 =>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))
    (eq:a*A+b*B+c*C+d*D+e*E+f*G+g*H+h*J+i*K=0):
    a=0∧b=0∧c=0∧d=0∧e=0∧f=0∧g=0∧h=0∧i=0 := by
  obtain ⟨a,rfl⟩:=pa
  obtain ⟨b,rfl⟩:=pb
  obtain ⟨c,rfl⟩:=pc
  obtain ⟨d,rfl⟩:=pd
  obtain ⟨e,rfl⟩:=pe
  obtain ⟨f,rfl⟩:=pf
  obtain ⟨g,rfl⟩:=pg
  obtain ⟨h,rfl⟩:=ph
  obtain ⟨i,rfl⟩:=pi
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=indep9 a b c d e f g h i A B C D E G H J K nn sep eq
  simp

private theorem uBky (q v w:ℕ) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q+128,q+64,q+v,q+w,q+192,q+128+v,q+128+w,q+64+max v w] j %256) := by
  let P:Fin 9→ℕ:=![0,128,64,v,w,192,128+v,128+w,64+max v w]
  have pi:Function.Injective P:=by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [P] <;> omega
  have bd (j:Fin 9) : P j < 256 := by fin_cases j <;> simp [P] <;> omega
  have eq:![q,q+128,q+64,q+v,q+w,q+192,q+128+v,q+128+w,q+64+max v w] =
      fun j => q+P j:=by
    funext j
    fin_cases j <;> simp [P,add_assoc]
  intro i j h
  rw [eq] at h
  change (q+P i)%256=(q+P j)%256 at h
  have := bd i
  have := bd j
  apply pi
  omega

private theorem ndne62 {p:F[X]} {n:ℕ} (eq:p.natDegree=n) (h:0<n) : p≠0 := by
  intro z;rw [z,natDegree_zero] at eq;omega

noncomputable section
private def help62 (T V N E b : F[X]) := T*(V*E)+b*N*E^2

private theorem grid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:D≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn x₃) (p₄:udn x₄) (p₅:udn x₅)
    (p₆:udn x₆) (p₇:udn x₇) (p₈:udn x₈)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+x₃*(V*E)+x₄*W+
      x₅*(a*L*T*E^2+help62 T V N E b)+
      x₆*(a*L*(V*E)-b*help62 T V N E b)+
      x₇*(a*L*W-G*help62 T V N E b)+
      x₈*(a*(T*W+G*N*E^2)-D*help62 T V N E b)=0):
    x₀=0∧x₁=0∧x₂=0∧x₃=0∧x₄=0∧x₅=0∧x₆=0∧x₇=0∧x₈=0 := by
  have ln:=ndne62 dl (by decide)
  have tn:=ndne62 dt (by decide)
  have vn:=ndne62 dv (by omega)
  have wn:=ndne62 dw (by omega)
  have e2:=pow_ne_zero 2 en
  let U:=help62 T V N E b
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul ln e2,d0,dl];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul tn e2,d0,dt];omega
  have d3:(V*E).natDegree=2*E.natDegree+v:=by rw[natDegree_mul vn en,dv];omega
  have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree≤2*E.natDegree+32 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=2*E.natDegree+64+v:=by
    have h:(T*(V*E)).natDegree=2*E.natDegree+64+v:=by
      rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3];omega
    have:=nlow b db
    unfold U help62
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=ndne62 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+192:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+192:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl];omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=2*E.natDegree+128+v:=by
    have h:(a*L*(V*E)).natDegree=2*E.natDegree+128+v:=by
      rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3];omega
    have low:=natDegree_mul_le (p:=b) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=2*E.natDegree+128+w:=by
    have h:(a*L*W).natDegree=2*E.natDegree+128+w:=by
      rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw];omega
    have low:=natDegree_mul_le (p:=G) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=2*E.natDegree+64+max v w:=by
    have h:(T*W).natDegree=2*E.natDegree+64+w:=by rw[natDegree_mul tn wn,dt,dw];omega
    have:=nlow G dG
    have h':(T*W+G*N*E^2).natDegree=2*E.natDegree+64+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul an (ndne62 h' (by omega))
    have hd:=natDegree_mul Dn un
    by_cases hv:v<w
    · rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)];omega
  refine uAz8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw [d0,d1,d2,d3,dw,d5,d6,d7,d8]
  exact uBky _ _ _ vp vl wp wl nw ne lt

private theorem mid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:D≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    (pa:udn a) (pb:udn b) (pD:udn D) (pG:udn G)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
    (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+y₀*(V*E)+z₀*W+
      (b*y₁+a*y₂+G*z₁+D*z₂)*(L*T*E^2)+
      y₁*(L*(V*E))+y₂*help62 T V N E b+
      z₁*(L*W)+z₂*(T*W+G*N*E^2)=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have pg:=(((pb.mul p₄).add (pa.mul p₅)).add (pG.mul p₇)).add (pD.mul p₈)
  have q:=grid62 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
    (pa.mul p₀) (pa.mul p₁) (pa.mul p₂) (pa.mul p₃) (pa.mul p₆) pg p₄ p₇ p₈ (by linear_combination a*eq)
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  rw [r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
  exact ⟨(mul_eq_zero.mp r0).resolve_left an,(mul_eq_zero.mp r1).resolve_left an,
    (mul_eq_zero.mp r2).resolve_left an,(mul_eq_zero.mp r3).resolve_left an,r4,
    (mul_eq_zero.mp r).resolve_left an,(mul_eq_zero.mp r6).resolve_left an,r7,r8⟩

private theorem tri62 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
    (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
    (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  have pB:udn (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
  have pC:udn (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
  have A0:udn (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
    (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
  have A1:udn (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
    ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
  have A2:udn (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
    ((((p₂.add (pc.mul p₅)).add (pu.mul p₈)).add ((pb.mul p₃).add (pg.mul p₆))).add pB).add (pC.mul pm)
  have q:=mid62 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
    pa pb (pd.sub (pa.mul ph)) (pg.sub (pb.mul ph)) A0 A1 A2
    (p₃.add (ph.mul p₆)) (p₄.add (ph.mul p₇)) (p₅.add (ph.mul p₈)) p₆ p₇ p₈ (by
      unfold help62
      rw [rw0,rv] at eq
      linear_combination eq-(a*y₁+d*z₁)*E^2*ll-(b*y₂+g*z₂)*E^2*tt)
  obtain ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩:=q
  simp only[mul_zero,add_zero] at r3 r4 r5
  rw [r3] at r0
  simp only[r3,r4,r5,mul_zero,zero_mul,add_zero] at r0 r1 r2
  exact ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩

theorem uBAX {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
    (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
       x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
       x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
    x₀=0∧y₀=0∧z₀=0∧x₁=0∧y₁=0∧z₁=0∧x₂=0∧y₂=0∧z₂=0:=by
  have pw:=udn.pow (F:=F)
  have q:=tri62 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    ((pw x₀).add (pk.mul (pw x₂))) ((pw x₁).add (pj.mul (pw x₂))) (pw x₂)
    ((pw y₀).add (pk.mul (pw y₂))) ((pw y₁).add (pj.mul (pw y₂))) (pw y₂)
    ((pw z₀).add (pk.mul (pw z₂))) ((pw z₁).add (pj.mul (pw z₂))) (pw z₂) (by
      rw [ll] at rel
      linear_combination rel)
  obtain ⟨x0,x1,x2,y0,y1,y2,z0,z1,z2⟩:=q
  simp only [x2,y2,z2,mul_zero,add_zero] at x0 x1 y0 y1 z0 z1
  exact ⟨eq_zero_of_pow_eq_zero x0,eq_zero_of_pow_eq_zero y0,eq_zero_of_pow_eq_zero z0,
    eq_zero_of_pow_eq_zero x1,eq_zero_of_pow_eq_zero y1,eq_zero_of_pow_eq_zero z1,
    eq_zero_of_pow_eq_zero x2,eq_zero_of_pow_eq_zero y2,eq_zero_of_pow_eq_zero z2⟩

open ucw uoI
theorem uAz7 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
    (_lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:max e.natDegree p.natDegree ≤ 58)
    (bad8:p.natDegree≠e.natDegree+8) (bad16:p.natDegree≠e.natDegree+16)
    (bad32:p.natDegree≠e.natDegree+32)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X])
    (rel:let L:=linear η low6;let r:=e*linear η high6+p
         a₀^256*e^2+b₀^256*r*e+c₀^256*r^2+
         a₁^256*L*e^2+b₁^256*L*r*e+c₁^256*L*r^2+
         a₂^256*L^2*e^2+b₂^256*L^2*r*e+c₂^256*L^2*r^2=0):
    a₀=0∧b₀=0∧c₀=0∧a₁=0∧b₁=0∧c₁=0∧a₂=0∧b₂=0∧c₂=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss⟩:=uBhp η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-h*p*e
  let v:=max 32 (p.natDegree-e.natDegree)
  let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (ndne62 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (ndne62 dw0 (by decide))
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W
    unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have rw0:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact uBAX en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

private theorem uCno (q v w r:ℕ)
    (vp:q<v+32) (vl:v<q+64) (wp:q<w+32) (wl:w<q+128)
    (nw:w≠q+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠q) (nu:w≠q) (dr:r=w∨r=max v w) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q+128,q+64,v,w,q+192,128+v,128+w,64+r] j %256) := by
  have dr0:q<r+32 ∧ r<q+128 ∧ r≠q ∧ r≠q+64 ∧ w<r+64 ∧ v<r+64 ∧ r<w+64 ∧ r<v+64 := by omega
  clear dr
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
private theorem uCnw {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn x₃) (p₄:udn x₄) (p₅:udn x₅)
    (p₆:udn x₆) (p₇:udn x₇) (p₈:udn x₈)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+x₃*(V*E)+x₄*W+
      x₅*(a*L*T*E^2+help62 T V N E b)+
      x₆*(a*L*(V*E)-b*help62 T V N E b)+
      x₇*(a*L*W-G*help62 T V N E b)+
      x₈*(a*(T*W+G*N*E^2)-D*help62 T V N E b)=0):
    x₀=0∧x₁=0∧x₂=0∧x₃=0∧x₄=0∧x₅=0∧x₆=0∧x₇=0∧x₈=0 := by
  have ln:=ndne62 dl (by decide)
  have tn:=ndne62 dt (by decide)
  have e2:=pow_ne_zero 2 en
  let U:=help62 T V N E b
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul ln e2,d0,dl]<;>omega
  have d2:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul tn e2,d0,dt]<;>omega
  have d3:(V*E).natDegree=v:=by rw[natDegree_mul vn en,dv]<;>omega
  have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree≤2*E.natDegree+32 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=64+v:=by
    have h:(T*(V*E)).natDegree=64+v:=by
      rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3]<;>omega
    have:=nlow b db
    unfold U help62
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=ndne62 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+192:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+192:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl]<;>omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=128+v:=by
    have h:(a*L*(V*E)).natDegree=128+v:=by
      rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3]<;>omega
    have low:=natDegree_mul_le (p:=b) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=128+w:=by
    have h:(a*L*W).natDegree=128+w:=by
      rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw]<;>omega
    have low:=natDegree_mul_le (p:=G) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  let r:=if D=0 then w else max v w
  have dr:r=w∨r=max v w:=by unfold r;split<;>simp
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=64+r:=by
    have h:(T*W).natDegree=64+w:=by rw[natDegree_mul tn wn,dt,dw]<;>omega
    have:=nlow G dG
    have h':(T*W+G*N*E^2).natDegree=64+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul an (ndne62 h' (by omega))
    by_cases Dn:D=0
    · unfold r;rw [if_pos Dn,Dn,zero_mul,sub_zero]<;>omega
    unfold r;rw[if_neg Dn]
    have hd:=natDegree_mul Dn un
    by_cases hv:v<w
    · rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)]<;>omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)]<;>omega
  refine uAz8 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw [d5,d6,d7,d8,d1,d2,d3,dw,d0]
  exact uCno _ _ _ _ vp vl wp wl nw ne lt nl nv nu dr

private theorem uCnx {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    (pa:udn a) (pb:udn b) (pD:udn D) (pG:udn G)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
    (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+y₀*(V*E)+z₀*W+
      (b*y₁+a*y₂+G*z₁+D*z₂)*(L*T*E^2)+
      y₁*(L*(V*E))+y₂*help62 T V N E b+
      z₁*(L*W)+z₂*(T*W+G*N*E^2)=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have pg:=(((pb.mul p₄).add (pa.mul p₅)).add (pG.mul p₇)).add (pD.mul p₈)
  have q:=uCnw en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    (pa.mul p₀) (pa.mul p₁) (pa.mul p₂) (pa.mul p₃) (pa.mul p₆) pg p₄ p₇ p₈ (by linear_combination a*eq)
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  rw [r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
  exact ⟨(mul_eq_zero.mp r0).resolve_left an,(mul_eq_zero.mp r1).resolve_left an,
    (mul_eq_zero.mp r2).resolve_left an,(mul_eq_zero.mp r3).resolve_left an,r4,
    (mul_eq_zero.mp r).resolve_left an,(mul_eq_zero.mp r6).resolve_left an,r7,r8⟩

private theorem uCnz {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
    (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
    (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
    (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  have pB:udn (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
  have pC:udn (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
  have A0:udn (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
    (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
  have A1:udn (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
    ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
  have A2:udn (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
    ((((p₂.add (pc.mul p₅)).add (pu.mul p₈)).add ((pb.mul p₃).add (pg.mul p₆))).add pB).add (pC.mul pm)
  have q:=uCnx en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    pa pb (pd.sub (pa.mul ph)) (pg.sub (pb.mul ph)) A0 A1 A2
    (p₃.add (ph.mul p₆)) (p₄.add (ph.mul p₇)) (p₅.add (ph.mul p₈)) p₆ p₇ p₈ (by
      unfold help62
      rw [rw0,rv] at eq
      linear_combination eq-(a*y₁+d*z₁)*E^2*ll-(b*y₂+g*z₂)*E^2*tt)
  obtain ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩:=q
  simp only[mul_zero,add_zero] at r3 r4 r5
  rw [r3] at r0
  simp only[r3,r4,r5,mul_zero,zero_mul,add_zero] at r0 r1 r2
  exact ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩

theorem uBAw {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
    (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
    (pu:udn u) (pt:udn t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
    (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
       x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
       x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
    x₀=0∧y₀=0∧z₀=0∧x₁=0∧y₁=0∧z₁=0∧x₂=0∧y₂=0∧z₂=0:=by
  have pw:=udn.pow (F:=F)
  have q:=uCnz en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    ((pw x₀).add (pk.mul (pw x₂))) ((pw x₁).add (pj.mul (pw x₂))) (pw x₂)
    ((pw y₀).add (pk.mul (pw y₂))) ((pw y₁).add (pj.mul (pw y₂))) (pw y₂)
    ((pw z₀).add (pk.mul (pw z₂))) ((pw z₁).add (pj.mul (pw z₂))) (pw z₂) (by
      rw [ll] at rel
      linear_combination rel)
  obtain ⟨x0,x1,x2,y0,y1,y2,z0,z1,z2⟩:=q
  simp only [x2,y2,z2,mul_zero,add_zero] at x0 x1 y0 y1 z0 z1
  exact ⟨eq_zero_of_pow_eq_zero x0,eq_zero_of_pow_eq_zero y0,eq_zero_of_pow_eq_zero z0,
    eq_zero_of_pow_eq_zero x1,eq_zero_of_pow_eq_zero y1,eq_zero_of_pow_eq_zero z1,
    eq_zero_of_pow_eq_zero x2,eq_zero_of_pow_eq_zero y2,eq_zero_of_pow_eq_zero z2⟩


end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Grid

section UnitNarrow62Eight
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

theorem uAry (p : F[X]) (n : ℕ) :
 (p^2).coeff n = if 2 ∣ n then (p.coeff (n/2))^2 else 0 := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
   rw [add_pow_char _ _ 2, coeff_add, hp, hq, coeff_add, add_pow_char _ _ 2]
   split <;>simp
 | monomial j x =>
   rw [← C_mul_X_pow_eq_monomial,mul_pow,←pow_mul,←map_pow,C_mul_X_pow_eq_monomial,
     C_mul_X_pow_eq_monomial]
   by_cases h : j*2=n
   · subst n
     simp [coeff_monomial, Finsupp.single_apply]
   · rw [coeff_monomial,Finsupp.single_apply,ite_eq_right h]
     split
     · rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (show j ≠ n/2 by omega)]
       simp
     · rfl

private def uAVr {K : Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ : K) :=
 (((w₀^2+h^2*w₁)^2+h^6*w₂)^2+h^14*w₃)^2+h^30*w₄

private theorem uBUc :
 uAVr coh62 (atIndex coW62 0) (atIndex coW62 1) (atIndex coW62 2)
  (atIndex coW62 3) (atIndex coW62 4) ≠ 0 := by decide +kernel

private theorem uD0y (h x₀ x₁ x₂ x₃ : F) :
 uAVr h (h*x₀) (x₀^2+h*x₁) (x₁^2+h*x₂) (x₂^2+h*x₃) (x₃^2)=0 := by
 unfold uAVr
 have h1 : (h*x₀)^2+h^2*(x₀^2+h*x₁)=h^3*x₁ := by
  rw [mul_pow,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h2 : (h^3*x₁)^2+h^6*(x₁^2+h*x₂)=h^7*x₂ := by
  rw [mul_pow,←pow_mul,show 3*2=6 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h3 : (h^7*x₂)^2+h^14*(x₂^2+h*x₃)=h^15*x₃ := by
  rw [mul_pow,←pow_mul,show 7*2=14 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,mul_pow,←pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]

private theorem uCb4 (η : BF64 →+* F) (A : F[X]) (da : A.natDegree≤8) :
 0 < (linear η coW62+A^2-C (η coh62)*A).natDegree := by
 by_contra! lo
 have step (n : ℕ) : η (atIndex coW62 n) = (A^2).coeff (2^n) + η coh62*A.coeff (2^n) := by
  have hi := coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0 < 2^n by positivity))
  rw [coeff_sub,coeff_add,uek,coeff_C_mul] at hi
  have t := eq_sub_of_add_eq (sub_eq_zero.mp hi)
  rw [t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have no := (map_ne_zero η).mpr uBUc
 simp only [uAVr,map_add,map_mul,map_pow,step,uAry] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (da.trans_lt (show 8<16 by decide))]
 exact uD0y _ _ _ _ _

theorem uBCZ (A B e p : F[X]) (d:ℕ)
 (de : e≠0) (dp : p.natDegree≤e.natDegree+d) (hB:B.natDegree≤e.natDegree)
 (eq : B+e*A=p) : A.natDegree≤d := by
 by_cases an:A=0
 ·simp [an]
 have t : e*A = p-B := eq_sub_of_add_eq' eq
 have h := natDegree_sub_le p B
 rw [←t,natDegree_mul de an] at h
 omega

theorem uASy (e p : F[X]) (he : 0<e.natDegree) :
 ∃ A B : F[X],B.natDegree < e.natDegree ∧ B+e*A=p := by
 exact ⟨p/e,p%e,natDegree_mod_lt p (by omega),EuclideanDomain.mod_add_div _ _⟩

private theorem uBko (η : BF64 →+* F) {e p:F[X]} (he : 0<e.natDegree)
 (dp : p.natDegree ≤ e.natDegree+8) :
 2*e.natDegree < (e^2*linear η coW62+p^2-C (η coh62)*p*e).natDegree := by
 obtain ⟨A,B,bl,ef⟩ := uASy e p he
 have en : e≠0 := by intro z;rw [z,natDegree_zero] at he;omega
 have da := uBCZ A B e p _ en dp bl.le ef
 have o := uCb4 η A da
 have nz : linear η coW62 + A^2 - C (η coh62)*A ≠0 := by
  intro z;rw [z,natDegree_zero] at o;omega
 have h := natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have t : (B^2-C (η coh62)*B*e).natDegree≤2*e.natDegree := by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
 have eq : e^2*linear η coW62+p^2-C (η coh62)*p*e =
   e^2*(linear η coW62+A^2-C (η coh62)*A)+(B^2-C (η coh62)*B*e) := by
  rw [← ef,add_pow_char _ _ 2];ring
 rw [eq,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega

theorem uAuI [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:max e.natDegree p.natDegree ≤ 55)
    (gap : p.natDegree=e.natDegree+8)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X])
    (rel:let L:=linear η low6;let r:=e*linear η high6+p
         a₀^256*e^2+b₀^256*r*e+c₀^256*r^2+
         a₁^256*L*e^2+b₁^256*L*r*e+c₁^256*L*r^2+
         a₂^256*L^2*e^2+b₂^256*L^2*r*e+c₂^256*L^2*r^2=0):
    a₀=0∧b₀=0∧c₀=0∧a₁=0∧b₁=0∧c₁=0∧a₂=0∧b₂=0∧c₂=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=uASq η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-h*p*e
  have nz : V₀≠0 := by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv : V.natDegree=e.natDegree+32 := by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have low : 2*e.natDegree < W.natDegree := by
    unfold W
    rw [w₀,h₀]
    exact uBko η (by omega) gap.le
  have high : W.natDegree ≤ 2*e.natDegree+16 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
    exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  let w := W.natDegree-2*e.natDegree
  have dw : W.natDegree=2*e.natDegree+w := by unfold w;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have rw0:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact uBAX en dl dt dv dw dn (by decide) (by decide)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Eight
end
section
section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5400
namespace ProximityPrize.SubmissionBinaryLower.ucG.uvA
open Polynomial ucw uoI ujy
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X

private theorem uq5 [PerfectRing F 2] (i : ℕ) (p : F[X]) :
    ∃ q : F[X], residue 256 i p = Polynomial.X ^ i * q ^ 256 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ea⟩ := hp
    obtain ⟨b, eb⟩ := hq
    exact ⟨a + b, by rw [residue_add, ea, eb, show (256 : ℕ) = 2 ^ 8 by decide, add_pow_char_pow _ _ 2, mul_add]⟩
  | monomial n c =>
    by_cases eq : n % 256 = i
    · have h : residue 256 i (monomial n c) = monomial n c := by
        ext j
        by_cases k : n = j
        · subst j; simp [coeff_residue, eq]
        · simp [coeff_residue, coeff_monomial, k]
      let z := ((frobeniusEquiv F 2).symm^[8]) c
      have d : z ^ 256 = c := iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 8
      refine ⟨C z * Polynomial.X ^ (n / 256), ?_⟩
      rw [h, ← C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, d, ← pow_mul, mul_left_comm, ← pow_add,
        show i + n / 256 * 256 = n by omega]
    · refine ⟨0, ?_⟩
      rw [zero_pow (by decide : (256 : ℕ) ≠ 0), mul_zero]
      ext j
      by_cases k : n = j
      · subst j; simp [coeff_residue, eq]
      · simp [coeff_residue, coeff_monomial, k]


private def project (i : ℕ) (p : F[X][X]) : F[X][X] :=
 AddMonoidAlgebra.ofCoeff (p.coeff.filter (fun n => n % 256 = i))

private theorem uAWW (i : ℕ) (p : F[X][X]) (n : ℕ) :
 (project i p).coeff n = if n % 256 = i then p.coeff n else 0 := by
 rw [project,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]

private theorem uAkl (i : ℕ) (p q : F[X][X]) :
 project i (p+q) = project i p + project i q := by
 ext n
 simp only [uAWW,coeff_add]
 split_ifs <;> simp

private theorem uBCQ (i : ℕ) (a : F[X]) (p : F[X][X]) :
 project i (C a*p) = C a*project i p := by
 ext n
 simp only [uAWW,coeff_C_mul]
 split_ifs <;> simp

private theorem uDAP (i : ℕ) (p : F[X][X]) :
 project i (X^256*p) = X^256*project i p := by
 ext n
 simp only [uAWW,coeff_X_pow_mul']
 split_ifs <;> simp <;> omega

private theorem uBCS (i : ℕ) {p : F[X][X]} (dv : (X+C X)^256 ∣ p) :
 (project i p).eval X = 0 := by
 obtain ⟨v,rfl⟩ := dv
 rw [show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,show (2:ℕ)^8=256 by decide,
  add_mul, ← map_pow,uAkl,uDAP,uBCQ]
 simp [CharTwo.add_self_eq_zero]

private theorem uBCR (i : ℕ) (p a : F[X]) :
 (project i (C a * here p)).eval X = a * residue 256 i p := by
 have eq : project i (here p) = here (residue 256 i p) := by
  ext n
  simp only [uAWW,here, coeff_map,coeff_residue]
  split_ifs <;>simp
 rw [uBCQ,eq,eval_mul,eval_C,here,eval_map,eval₂_C_X]

private theorem swapHere (p : F[X]) : Bivariate.swap (here p) = C p := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [here,Polynomial.map_add,map_add] at *;rw [hp,hq]
 | monomial j x =>
   rw [← C_mul_X_pow_eq_monomial]
   simp only [here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     map_mul,map_pow,Bivariate.swap_C_C,Bivariate.swap_Y]

private theorem swapStep (p : F[X]) : Bivariate.swap (step p) = step p := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [step,here,Polynomial.map_add,add_comp,map_add] at *;rw [hp,hq]
 | monomial j x =>
   rw [← C_mul_X_pow_eq_monomial]
   simp only [step,here,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
     mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,map_add,Bivariate.swap_C_C,Bivariate.swap_Y,
     Bivariate.swap_C, add_comm]

private theorem swapCoeff (p : F[X][X]) (i j : ℕ) :
 ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
 | monomial n p =>
   induction p using Polynomial.induction_on' with
   | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
   | monomial m c =>
     rw [Bivariate.swap_monomial_monomial]
     by_cases hi : m = i <;> by_cases hj : n = j <;> simp [coeff_monomial,Finsupp.single_apply, *]

private theorem allShift {R : Finset F} (P : F[X][X])
 (small : (Bivariate.swap P).natDegree < R.card)
 (zero : ∀ x ∈ R, X^256 ∣ P.map (evalRingHom x)) :
 (X+C X)^256 ∣ taylorAlgHom X P := by
 have u : X^256 ∣ P := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  apply vanish_on _ R
  · apply lt_of_le_of_lt _ small
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [← swapCoeff, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]
  · intro x hx
    have h := X_pow_dvd_iff.mp (zero x hx) j hj
    simpa using h
 simpa using _root_.map_dvd (taylorAlgHom X) u


variable {S : Source F} {p h l : F[X]}

private def loc (w : Fin 3 → Fin 3 → F[X]) (e p h l : F[X]) : F[X][X] :=
 ∑ i, ∑ j, step (w i j) * (C e*here h + C p)^i.val * C e^(2-i.val) * here l^j.val

private theorem loc_deg {w : Fin 3 → Fin 3 → F[X]} {e : F[X]} {k d : ℕ}
 (dw : ∀ i j,(w i j).natDegree ≤ k) (de : e.natDegree ≤ d) (dp : p.natDegree ≤ d) :
 (Bivariate.swap (loc w e p h l)).natDegree ≤ k+2*d := by
 simp only [loc,map_sum,map_mul,map_add,map_pow,swapStep,swapHere,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m : (here e * C h + here p).natDegree ≤ d :=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero]; exact (here_deg e).trans de)) ((here_deg p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,←add_mul,show i.val+(2-i.val)=2 by omega]

private theorem evalLoc {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
 (w : Fin 3 → Fin 3 → F[X]) (e p h l : F[X]) :
 see σ y x (loc w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(2-i.val) * (l.eval₂ σ y)^j.val := by
 simp only [loc,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]

private theorem loc_zero {w : Fin 3 → Fin 3 → F[X]} (f : Frame S 256 8192 h l p)
 (rel : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0)
 (x : F) (hx : S.J.eval x=0 ∧ S.U.eval x=0 ∧ S.e.eval x ≠0) :
 X^256 ∣ (loc w S.e p h l).map (evalRingHom x) := by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q : F[X] →+* A:=Ideal.Quotient.mk I
 rw [← Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
 change q _ = 0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI : Nontrivial A:=ht
 let σ : F →+* A:=q.comp C
 let y := q X
 let a := σ x
 haveI : CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil : y^(2^8)=0 := by
  unfold y
  rw [←map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
 have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj : S.e.eval₂ σ a*h.eval₂ σ a = p.eval₂ σ a := by
  have z : S.J.eval₂ σ a = 0 := by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh : S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a = S.e.eval₂ σ a*h.eval₂ σ (a+y) := by
  rw [f.high A σ a y,←hj,mul_add,add_comm]
 have u : S.U.eval₂ σ (a+y) = l.eval₂ σ y * (S.e.eval₂ σ a)^256 := by
  have z : S.U.eval₂ σ a = 0 := by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil, step_pow σ a y 8 nil]
  linear_combination z
 have evQ : (q.comp (mapRingHom (evalRingHom x))) =
  (see σ y a) := by
  ext <;> simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc w S.e p h l) = 0
 rw [evQ]
 rw [evalLoc,hh]
 apply (hu.pow 512).mul_right_inj.mp
 rw [mul_zero]
 have vv := congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil] at vv
 rw [← mul_zero ((S.e.eval₂ σ a)^2),←vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri := show i.val+(2-i.val)=2 by omega
 have rj := show j.val+(2-j.val)=2 by omega
 generalize (S.e.eval₂ σ a) = v
 have i2 : v^i.val * v^(2-i.val)=v^2 := by rw [←pow_add,ri]
 have j2 : (v^(2^8))^j.val * (v^(2^8))^(2-j.val)=v^512 := by rw [←pow_add,rj,←pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^512*i2-v^2*j2)


private theorem undo (p : F[X]) :
 taylorAlgHom X (step p) = here p := by
 change taylor X (taylor X (here p)) = _
 rw [taylor_taylor,CharTwo.add_self_eq_zero,taylor_zero]

private theorem spread (p : F[X]) (add : AddPoly p) :
 taylorAlgHom X (here p) = C p + here p := by
 have a := add (F[X][X]) (C.comp C) (C X) X
 have b : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) (C X) =
   C.comp (RingHom.id F[X]) := by ext <;> simp
 have c : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) X = mapRingHom C := by ext <;> simp
 have d : eval₂RingHom ((C : F[X] →+* F[X][X]).comp C) (C X+X) =
   (taylorAlgHom X).toRingHom.comp (mapRingHom C) := by
  have et (v : F[X][X]) : (taylorAlgHom X) v = taylor X v := rfl
  ext <;> simp [et,taylor_apply,add_comm]
 exact (DFunLike.congr_fun d p).symm.trans (a.trans
  (congrArg₂ (· + ·) (DFunLike.congr_fun b p) (DFunLike.congr_fun c p)))


def Independent (e r L : F[X]) : Prop :=
 ∀ a b c d f g h i j : F[X],
  a^256*e^2 + b^256*r*e + c^256*r^2 + d^256*L*e^2 + f^256*L*r*e +
    g^256*L*r^2 + h^256*L^2*e^2 + i^256*L^2*r*e + j^256*L^2*r^2 = 0 →
  a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 ∧ j=0

private def expand (e r L a b c d f g h i j : F[X]) : F[X][X] :=
 C (e^2)*here a + C (r*e)*here b + C (r^2)*here c +
 C (L*e^2)*here d + C (L*r*e)*here f + C (L*r^2)*here g +
 C (L^2*e^2)*here h + C (L^2*r*e)*here i + C (L^2*r^2)*here j

private theorem kill [PerfectRing F 2] {e r L : F[X]} (ind : Independent e r L)
 (a b c d f g h i j : F[X])
 (van : (X+C X)^256 ∣ expand e r L a b c d f g h i j) :
 a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 ∧ j=0 := by
 have pass (t : ℕ) :
   residue 256 t a = 0 ∧ residue 256 t b = 0 ∧ residue 256 t c = 0 ∧
   residue 256 t d = 0 ∧ residue 256 t f = 0 ∧ residue 256 t g = 0 ∧
   residue 256 t h = 0 ∧ residue 256 t i = 0 ∧ residue 256 t j = 0 := by
  have z := uBCS t van
  simp only [expand,uAkl,eval_add,uBCR] at z
  obtain ⟨a',ha⟩ := uq5 t a
  obtain ⟨b',hb⟩ := uq5 t b
  obtain ⟨c',hc⟩ := uq5 t c
  obtain ⟨d',hd⟩ := uq5 t d
  obtain ⟨f',hf⟩ := uq5 t f
  obtain ⟨g',hg⟩ := uq5 t g
  obtain ⟨h',hh⟩ := uq5 t h
  obtain ⟨i',hi⟩ := uq5 t i
  obtain ⟨j',hj⟩ := uq5 t j
  rw [ha,hb,hc,hd,hf,hg,hh,hi,hj] at z ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ind a' b' c' d' f' g' h' i' j' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have eq (v : F[X]) (z : ∀ t,residue 256 t v=0) : v=0 := by
  ext n
  simpa using congrArg (fun p : F[X] => p.coeff n) (z (n%256))
 exact ⟨eq a (fun t=>(pass t).1),eq b (fun t=>(pass t).2.1),eq c (fun t=>(pass t).2.2.1),
   eq d (fun t=>(pass t).2.2.2.1),eq f (fun t=>(pass t).2.2.2.2.1),
   eq g (fun t=>(pass t).2.2.2.2.2.1),eq h (fun t=>(pass t).2.2.2.2.2.2.1),
   eq i (fun t=>(pass t).2.2.2.2.2.2.2.1),eq j (fun t=>(pass t).2.2.2.2.2.2.2.2)⟩

private theorem ident {e : F[X]} (w : Fin 3 → Fin 3 → F[X]) (hh : AddPoly h) (ll : AddPoly l) :
 taylorAlgHom X (loc w e p h l) =
 expand e (e*h+p) l
  (w 0 0+w 1 0*h+w 2 0*h^2+w 0 1*l+w 1 1*h*l+w 2 1*h^2*l+w 0 2*l^2+w 1 2*h*l^2+w 2 2*h^2*l^2)
  (w 1 0+w 1 1*l+w 1 2*l^2) (w 2 0+w 2 1*l+w 2 2*l^2)
  (w 0 1+w 1 1*h+w 2 1*h^2) (w 1 1) (w 2 1)
  (w 0 2+w 1 2*h+w 2 2*h^2) (w 1 2) (w 2 2) := by
 have ct (v : F[X]) : taylorAlgHom X (C v) = C v := taylor_C _ _
 simp only [loc,map_sum,map_mul,map_add,map_pow,ct,undo,spread _ hh,spread _ ll,
   Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two, Nat.sub_zero,
   show (2:ℕ)-1=1 by decide,Nat.sub_self,pow_zero,pow_one,mul_one]
 simp only [expand,here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
   add_pow_char _ _ 2]
 ring_nf
 simp only [CharTwo.two_eq_zero,mul_zero,add_zero,zero_add]


private theorem clearGrid [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (big : 1044 < R.card) (de : S.e.natDegree ≤ 58) (dp : p.natDegree ≤ 58)
 (ind : Independent S.e (S.e*h+p) l)
 (w : Fin 3 → Fin 3 → F[X]) (dw : ∀ i j,(w i j).natDegree≤928)
 (van : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0) :
 ∀ i j,w i j = 0 := by
 have dv := allShift (loc w S.e p h l) ((loc_deg dw de dp).trans_lt big)
  (fun x hx => loc_zero f van x (rt _ hx))
 rw [ident w f.high f.low] at dv
 obtain ⟨a,b,c,d,u,v,g,i,j⟩ := kill ind _ _ _ _ _ _ _ _ _ dv
 simp only [u,v,i,j,zero_mul,add_zero] at b c d g
 simp only [u,v,i,j,b,c,d,g,zero_mul,add_zero] at a
 intro s t
 fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i | exact j

theorem uBCD [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14975)
 (ind : Independent S.e (S.e*h+p) l) :
 8 * R.card ≤ 17312 + 2 * S.U.natDegree := by
 by_cases small : R.card ≤ 1044
 · omega
 have top := f.top
 have de : S.e.natDegree ≤ 58 := by omega
 have dp : p.natDegree ≤ 58 := by omega
 have ax := f.u4e dh (by decide) 58 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 3 × Fin 3 × Fin 929) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 2 (2*S.ℓ) (2*58+928) (B z) := by
  have p1 : Packed S 2 0 (2*58) (h^z.1.val) := by
   have q := (ax.1.pow (2-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 2 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (2*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(2-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (2-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 2*58+928) (by omega)
 have deg (z) : (B z).natDegree ≤ 16384+2*S.U.natDegree+928 := by
  have d1 : (h^z.1.val).natDegree ≤ 16384 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(2-z.2.1.val)).natDegree ≤ 2*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(2-z.2.1.val)=2 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 3 × Fin 3 × Fin 929 → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i j : Fin 3) : F[X] := row (fun t : Fin 929 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(2-j.val)) = 0 := by
   rw [←hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr := clearGrid f rt (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t : Fin 929 => w (i,j,t)) (zr i j) t
 have cnt : (2*58+928+1)*8 < Fintype.card (Fin 3 × Fin 3 × Fin 929) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   decide
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 2 (2*S.ℓ) (2*58+928) 8 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((16384+2*S.U.natDegree+928)/8) := ⟨8,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega

theorem price [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 8192 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14080)
 (ind : Independent S.e (S.e*h+p) l) :
 3 * R.card ≤ 4550 + S.U.natDegree := by
 have step:=uBCD f rt dh lo (by omega) ind
 omega





private def loc31 (w : Fin 4 → Fin 2 → F[X]) (e p h l : F[X]) : F[X][X] :=
 ∑ i, ∑ j, step (w i j) * (C e*here h + C p)^i.val * C e^(3-i.val) * here l^j.val

private theorem uCTQ {w : Fin 4 → Fin 2 → F[X]} {e : F[X]} {k d : ℕ}
 (dw : ∀ i j,(w i j).natDegree ≤ k) (de : e.natDegree ≤ d) (dp : p.natDegree ≤ d) :
 (Bivariate.swap (loc31 w e p h l)).natDegree ≤ k+3*d := by
 simp only [loc31,map_sum,map_mul,map_add,map_pow,swapStep,swapHere,Bivariate.swap_C]
 apply natDegree_sum_le_of_forall_le
 intro i _
 apply natDegree_sum_le_of_forall_le
 intro j _
 have m : (here e * C h + here p).natDegree ≤ d :=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans
   (by rw [natDegree_C,add_zero]; exact (here_deg e).trans de)) ((here_deg p).trans dp))
 apply natDegree_mul_le.trans
 rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
 apply natDegree_mul_le.trans
 rw [natDegree_pow]
 apply (Nat.add_le_add natDegree_mul_le (Nat.mul_le_mul_left _ ((here_deg e).trans de))).trans
 rw [natDegree_pow]
 apply (Nat.add_le_add_right (Nat.add_le_add ((step_deg _).trans (dw i j)) (Nat.mul_le_mul_left _ m)) _).trans
 rw [add_assoc,←add_mul,show i.val+(3-i.val)=3 by omega]

private theorem uCAs {A : Type} [CommRing A] (σ : F →+* A) (x y : A)
 (w : Fin 4 → Fin 2 → F[X]) (e p h l : F[X]) :
 see σ y x (loc31 w e p h l) =
 ∑ i,∑ j,(w i j).eval₂ σ (x+y)*(e.eval₂ σ x*h.eval₂ σ y + p.eval₂ σ x)^i.val *
  (e.eval₂ σ x)^(3-i.val) * (l.eval₂ σ y)^j.val := by
 simp only [loc31,map_sum,map_mul,map_add,map_pow,see_here,see_step,see_eval,add_comm]

private theorem uCTR {w : Fin 4 → Fin 2 → F[X]} (f : Frame S 256 8192 h l p)
 (rel : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0)
 (x : F) (hx : S.J.eval x=0 ∧ S.U.eval x=0 ∧ S.e.eval x ≠0) :
 X^256 ∣ (loc31 w S.e p h l).map (evalRingHom x) := by
 let I:=Ideal.span ({(X:F[X])^256}:Set F[X])
 let A:=F[X] ⧸ I
 let q : F[X] →+* A:=Ideal.Quotient.mk I
 rw [← Ideal.mem_span_singleton,←Ideal.Quotient.eq_zero_iff_mem]
 change q _ = 0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 letI : Nontrivial A:=ht
 let σ : F →+* A:=q.comp C
 let y := q X
 let a := σ x
 haveI : CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil : y^(2^8)=0 := by
  unfold y
  rw [←map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ev (t : F[X]) : t.eval₂ σ a = σ (t.eval x) := eval₂_at_apply _ _
 have hu : IsUnit (S.e.eval₂ σ a) := by rw [ev];exact (isUnit_iff_ne_zero.mpr hx.2.2).map σ
 have hj : S.e.eval₂ σ a*h.eval₂ σ a = p.eval₂ σ a := by
  have z : S.J.eval₂ σ a = 0 := by rw [ev,hx.1,map_zero]
  rw [f.ej,eval₂_add,eval₂_mul,mul_comm] at z
  simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left z
 have hh : S.e.eval₂ σ a*h.eval₂ σ y+p.eval₂ σ a = S.e.eval₂ σ a*h.eval₂ σ (a+y) := by
  rw [f.high A σ a y,←hj,mul_add,add_comm]
 have u : S.U.eval₂ σ (a+y) = l.eval₂ σ y * (S.e.eval₂ σ a)^256 := by
  have z : S.U.eval₂ σ a = 0 := by rw [ev,hx.2.1,map_zero]
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow] at z
  rw [f.eu,f.len,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.low A σ a y,
    show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil, step_pow σ a y 8 nil]
  linear_combination z
 have evQ : (q.comp (mapRingHom (evalRingHom x))) =
  (see σ y a) := by
  ext <;> simp [see,σ,a,y]
 change (q.comp (mapRingHom (evalRingHom x))) (loc31 w S.e p h l) = 0
 rw [evQ]
 rw [uCAs,hh]
 apply (hu.pow 256).mul_right_inj.mp
 rw [mul_zero]
 have vv := congrArg (eval₂RingHom σ (a+y)) rel
 simp only [map_zero,map_sum,map_mul,map_pow,coe_eval₂RingHom,u,
   show (256:ℕ)=2^8 by decide,step_pow σ a y 8 nil] at vv
 rw [← mul_zero ((S.e.eval₂ σ a)^3),←vv]
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 rw [mul_pow,mul_pow]
 have ri := show i.val+(3-i.val)=3 by omega
 have rj := show j.val+(1-j.val)=1 by omega
 generalize (S.e.eval₂ σ a) = v
 have i2 : v^i.val * v^(3-i.val)=v^3 := by rw [←pow_add,ri]
 have j2 : (v^(2^8))^j.val * (v^(2^8))^(1-j.val)=v^256 := by rw [←pow_add,rj,←pow_mul];rfl
 linear_combination (w i j).eval₂ σ (a+y)*(h.eval₂ σ (a+y))^i.val*(l.eval₂ σ y)^j.val *
   (v^256*i2-v^3*j2)


def u56 (e r L : F[X]) : Prop :=
 ∀ a b c d f g h i : F[X],
  a^256*e^3 + b^256*r*e^2 + c^256*r^2*e + d^256*r^3 +
    f^256*L*e^3 + g^256*L*r*e^2 + h^256*L*r^2*e + i^256*L*r^3 = 0 →
  a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0

private def uATM (e r L a b c d f g h i : F[X]) : F[X][X] :=
 C (e^3)*here a + C (r*e^2)*here b + C (r^2*e)*here c + C (r^3)*here d +
 C (L*e^3)*here f + C (L*r*e^2)*here g + C (L*r^2*e)*here h + C (L*r^3)*here i

private theorem kill31 [PerfectRing F 2] {e r L : F[X]} (ind : u56 e r L)
 (a b c d f g h i : F[X])
 (van : (X+C X)^256 ∣ uATM e r L a b c d f g h i) :
 a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 := by
 have pass (t : ℕ) :
   residue 256 t a = 0 ∧ residue 256 t b = 0 ∧ residue 256 t c = 0 ∧
   residue 256 t d = 0 ∧ residue 256 t f = 0 ∧ residue 256 t g = 0 ∧
   residue 256 t h = 0 ∧ residue 256 t i = 0 := by
  have z := uBCS t van
  simp only [uATM,uAkl,eval_add,uBCR] at z
  obtain ⟨a',ha⟩ := uq5 t a
  obtain ⟨b',hb⟩ := uq5 t b
  obtain ⟨c',hc⟩ := uq5 t c
  obtain ⟨d',hd⟩ := uq5 t d
  obtain ⟨f',hf⟩ := uq5 t f
  obtain ⟨g',hg⟩ := uq5 t g
  obtain ⟨h',hh⟩ := uq5 t h
  obtain ⟨i',hi⟩ := uq5 t i
  rw [ha,hb,hc,hd,hf,hg,hh,hi] at z ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ind a' b' c' d' f' g' h' i' (by
   apply mul_left_cancel₀ (pow_ne_zero t (X_ne_zero (R:=F)))
   linear_combination z)
  simp
 have eq (v : F[X]) (z : ∀ t,residue 256 t v=0) : v=0 := by
  ext n
  simpa using congrArg (fun p : F[X] => p.coeff n) (z (n%256))
 exact ⟨eq a (fun t=>(pass t).1),eq b (fun t=>(pass t).2.1),eq c (fun t=>(pass t).2.2.1),
   eq d (fun t=>(pass t).2.2.2.1),eq f (fun t=>(pass t).2.2.2.2.1),
   eq g (fun t=>(pass t).2.2.2.2.2.1),eq h (fun t=>(pass t).2.2.2.2.2.2.1),
   eq i (fun t=>(pass t).2.2.2.2.2.2.2)⟩

private theorem uCN6 {e : F[X]} (w : Fin 4 → Fin 2 → F[X]) (hh : AddPoly h) (ll : AddPoly l) :
 taylorAlgHom X (loc31 w e p h l) =
 uATM e (e*h+p) l
  (w 0 0+w 1 0*h+w 2 0*h^2+w 3 0*h^3+w 0 1*l+w 1 1*h*l+w 2 1*h^2*l+w 3 1*h^3*l)
  (w 1 0+w 3 0*h^2+w 1 1*l+w 3 1*h^2*l)
  (w 2 0+w 3 0*h+w 2 1*l+w 3 1*h*l)
  (w 3 0+w 3 1*l)
  (w 0 1+w 1 1*h+w 2 1*h^2+w 3 1*h^3)
  (w 1 1+w 3 1*h^2) (w 2 1+w 3 1*h) (w 3 1) := by
 have ct (v : F[X]) : taylorAlgHom X (C v) = C v := taylor_C _ _
 simp only [loc31,map_mul,map_add,map_pow,ct,undo,spread _ hh,spread _ ll,
   Fin.sum_univ_four,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Fin.val_two,
   show (3 : Fin 4).val = 3 by rfl, Nat.sub_zero,
   show (3:ℕ)-1=2 by decide,show (3:ℕ)-2=1 by decide, Nat.sub_self,pow_zero,pow_one,mul_one]
 have cube (x y : F[X][X]) : (x+y)^3=x^3+x^2*y+x*y^2+y^3 := by
  rw [pow_succ, add_pow_char _ _ 2]; ring
 simp only [uATM,here,map_add,map_mul,map_pow,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow, cube, add_pow_char _ _ 2]
 ring_nf
 simp only [show (3 : F[X][X])=1 by linear_combination (CharTwo.two_eq_zero (R:=F[X][X])), CharTwo.two_eq_zero,mul_zero,add_zero,zero_add,mul_one]


private theorem uBdg [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (big : 1320 < R.card) (de : S.e.natDegree ≤ 55) (dp : p.natDegree ≤ 55)
 (ind : u56 S.e (S.e*h+p) l)
 (w : Fin 4 → Fin 2 → F[X]) (dw : ∀ i j,(w i j).natDegree≤1155)
 (van : (∑ i,∑ j,w i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0) :
 ∀ i j,w i j = 0 := by
 have dv := allShift (loc31 w S.e p h l) ((uCTQ dw de dp).trans_lt big)
  (fun x hx => uCTR f van x (rt _ hx))
 rw [uCN6 w f.high f.low] at dv
 obtain ⟨a,b,c,d,u,v,g,i⟩ := kill31 ind _ _ _ _ _ _ _ _ dv
 simp only [i,zero_mul,add_zero] at d v g
 simp only [i,d,v,g,zero_mul,add_zero] at b c u
 simp only [i,d,v,g,b,c,u,zero_mul,add_zero] at a
 intro s t
 fin_cases s <;> fin_cases t <;> first | exact a | exact b | exact c | exact d | exact u | exact v | exact g | exact i

theorem uBCA [PerfectRing F 2] {R : Finset F} (f : Frame S 256 8192 h l p)
 (rt : Joint S R) (dh : h.natDegree = 8192) (lo : 12288 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 14080)
 (ind : u56 S.e (S.e*h+p) l) :
 3 * R.card ≤ 4550 + S.U.natDegree := by
 by_cases small : R.card ≤ 1320
 · omega
 have top := f.top
 have de : S.e.natDegree ≤ 55 := by omega
 have dp : p.natDegree ≤ 55 := by omega
 have ax := f.u4e dh (by decide) 55 (by omega)
 obtain ⟨_,_,pu,pv⟩ := f.pack le_rfl
 let B (z : Fin 4 × Fin 2 × Fin 1156) : F[X] :=
   h ^ z.1.val * S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val) * X^z.2.2.val
 have pk (z) : Packed S 3 (1*S.ℓ) (3*55+1155) (B z) := by
  have p1 : Packed S 3 0 (3*55) (h^z.1.val) := by
   have q := (ax.1.pow (3-z.1.val)).mul (ax.2.pow z.1.val)
   have hz : z.1.val ≤ 3 := by omega
   rw [one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ← add_mul,Nat.sub_add_cancel hz] at q
   exact q
  have p2 : Packed S 0 (1*S.ℓ) 0 (S.U ^ z.2.1.val * (S.e^256)^(1-z.2.1.val)) := by
   have q := (pu.pow z.2.1.val).mul (pv.pow (1-z.2.1.val))
   rw [mul_zero,mul_zero,zero_add,←add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega,
     f.len] at q
   rw [f.len]
   exact q
  simpa only [B,add_zero,zero_add,←mul_assoc] using ((p1.mul p2).shift z.2.2.val).raise
    (c' := 3*55+1155) (by omega)
 have deg (z) : (B z).natDegree ≤ 24576+1*S.U.natDegree+1155 := by
  have d1 : (h^z.1.val).natDegree ≤ 24576 := by rw [natDegree_pow,dh]; omega
  have d2 : (S.U^z.2.1.val * (S.e^256)^(1-z.2.1.val)).natDegree ≤ 1*S.U.natDegree := by
   apply natDegree_mul_le.trans
   rw [natDegree_pow,natDegree_pow,natDegree_pow]
   apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show 256*S.e.natDegree ≤ S.U.natDegree by omega)) _).trans
   rw [←add_mul,show z.2.1.val+(1-z.2.1.val)=1 by omega]
  unfold B
  rw [mul_assoc (h^z.1.val) (S.U^z.2.1.val)]
  exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add d1 d2)) (by rw [natDegree_X_pow];omega))
 have good (w : Fin 4 × Fin 2 × Fin 1156 → F) (nz : w≠0) :
  (∑ z,C (w z)*B z)≠0 := by
  intro hz
  let r (i : Fin 4) (j : Fin 2) : F[X] := row (fun t : Fin 1156 => w (i,j,t))
  have van : (∑ i,∑ j,r i j * h^i.val * S.U^j.val * (S.e^256)^(1-j.val)) = 0 := by
   rw [←hz, Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro i _
   rw [Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold r row
   rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro t _
   unfold B
   ring
  have zr := uBdg f rt (by omega) de dp ind r (fun _ _ => row_deg _) van
  apply nz
  funext ⟨i,j,t⟩
  exact row_zero (fun t : Fin 1156 => w (i,j,t)) (zr i j) t
 have cnt : (3*55+1155+1)*7 < Fintype.card (Fin 4 × Fin 2 × Fin 1156) := by
   simp only [Fintype.card_prod,Fintype.card_fin]
   decide
 obtain ⟨Q,qn,qd,cut⟩ := interpolateWith S B 3 (1*S.ℓ) (3*55+1155) 7 _ pk deg good
    (by rw [f.len]; decide) cnt
 have bound : Cut S ((24576+1*S.U.natDegree+1155)/7) := ⟨7,by decide,Q,qn,by omega,cut⟩
 have cc := cut_card bound rt
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.uvA
end
section
section UnitNarrow62LowSlope
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
variable {F : Type} [Field F] [CharP F 2]

private theorem wlin :
    atIndex coW62 0 + coh62 * atIndex coV62 0 =
    (cod62 + cog62 * coj62) * atIndex low6 0 := by
  simp only [← FastBF64.fastMul_eq]; decide +kernel
private theorem tlin : atIndex coT62 0 = coj62 * atIndex low6 0 := by
  simp only [← FastBF64.fastMul_eq]; decide +kernel

theorem uBNv (η : BF64 →+* F) (g:F[X]) (dg:g.natDegree=0)
    (nz:C (η cod62)-(C (η cog62)+g)*C (η coj62)≠0) :
    (linear η coW62+C (η coh62)*linear η coV62+g*linear η coT62).derivative≠0 := by
  intro bad
  have e := congrArg (fun p:F[X] => p.coeff 0) bad
  rw [eq_C_of_natDegree_eq_zero dg] at nz e
  rw [CharTwo.sub_eq_add,← map_add,← map_mul,← map_add] at nz
  have non : η cod62 + (η cog62 + g.coeff 0) * η coj62 ≠ 0 :=
    fun h => nz (by rw [h,map_zero])
  have first (xs : List BF64) : (linear η xs).coeff 1 = η (atIndex xs 0) :=
    uek η xs 0
  rw [coeff_derivative, coeff_zero] at e
  simp only [Nat.cast_zero,zero_add,one_mul,mul_one,coeff_add,coeff_C_mul,first] at e
  have ww := congrArg η wlin
  simp only [map_add,map_mul] at ww
  rw [ww,tlin,map_mul] at e
  exact mul_ne_zero non ((map_ne_zero η).mpr (by decide +kernel : atIndex low6 0 ≠ 0))
    (by linear_combination e)

end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
variable {F : Type} [Field F] [CharP F 2]

private theorem highMismatch :
    (cod62 - cog62*coj62)*atIndex coT62 6 ≠ coj62*atIndex (sq coV62) 6 := by
  rw [CharTwo.sub_eq_add]
  decide +kernel

theorem uCWF (η : BF64 →+* F) (P Q:F[X]) (dP:P.natDegree=0) (dQ:Q.natDegree=0)
    (U:F[X]) (eq:linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q + U^2=0) :
    C (η cog62)+P ≠ 0 ∧ 0<(linear η coV62 + U).natDegree := by
  have ds : (U^2).derivative=0 := by
    rw [pow_two, derivative_mul, mul_comm U, CharTwo.add_self_eq_zero]
  have de := congrArg derivative eq
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero dQ,
    derivative_C,add_zero,map_zero] at de
  have same : C (η cod62)=(C (η cog62)+P)*C (η coj62) := by
    by_contra mis
    exact uBNv η P dP (sub_ne_zero.mpr mis) de
  constructor
  · intro zero
    rw [zero,zero_mul] at same
    exact C_ne_zero.mpr ((map_ne_zero η).mpr (by decide +kernel : cod62 ≠ 0)) same
  rw [eq_C_of_natDegree_eq_zero dP,← map_add,← map_mul] at same
  have fixed := C_injective same
  by_contra low
  have hi : ((linear η coV62 + U)^2).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega)
  have us : U^2 = linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q := by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add,add_comm,eq]
  have vs : (linear η coV62)^2=linear η (sq coV62) :=
    (ucw.lsq (C.comp η) coV62 Polynomial.X).symm
  have w0 : (linear η coW62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((ujC η coW62 4 (by decide)).trans_lt (by decide))
  have v0 : (linear η coV62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((ujC η coV62 5 (by decide)).trans_lt (by decide))
  have q0 : Q.coeff (2^6)=0 := coeff_eq_zero_of_natDegree_lt (by rw [dQ]; decide)
  rw [add_pow_char _ _ 2,vs,us,eq_C_of_natDegree_eq_zero dP] at hi
  simp only [coeff_add,coeff_C_mul,w0,v0,q0,mul_zero,zero_add,add_zero,uek] at hi
  have rel : η (atIndex (sq coV62) 6)=P.coeff 0 * η (atIndex coT62 6) := by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add]
    exact hi
  apply highMismatch
  apply η.injective
  rw [map_mul,map_sub,map_mul,map_mul,rel,fixed]
  ring

end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62LowSlope

section UnitNarrow62Tall
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

private theorem Padd {a b : F[X]} (u : udn a) (v : udn b) : udn (a+b) :=
 u2Q u v
private theorem Pmul {a b : F[X]} (u : udn a) (v : udn b) : udn (a*b) :=
 uAiU u v
private theorem Psub {a b : F[X]} (u : udn a) (v : udn b) : udn (a-b) := by
 rw [sub_eq_add_neg,CharTwo.neg_eq]
 exact Padd u v

private def Free (p q r s u v w z : F[X]) : Prop :=
 ∀ ⦃a b c d e f g h : F[X]⦄,
 udn a → udn b → udn c → udn d → udn e → udn f → udn g → udn h →
 a*p+b*q+c*r+d*s+e*u+f*v+g*w+h*z=0 →
 a=0∧b=0∧c=0∧d=0∧e=0∧f=0∧g=0∧h=0

private theorem baseFree {p q r s u v w z : F[X]} {k t:ℕ}
 (pn:p≠0) (dp:p.natDegree=k) (dq:q.natDegree=k+128)
 (dr:r.natDegree=k+64) (ds:s.natDegree=k+t)
 (du:u.natDegree=k+192) (dv:v.natDegree=k+128+t)
 (dw:w.natDegree=k+64+t) (dz:z.natDegree=k+192+t)
 (tp:0<t) (tl:t<64) : Free p q r s u v w z := by
 intro a b c d e f g h pa pb pc pd pe pf pg ph he
 obtain ⟨a,rfl⟩ := pa
 obtain ⟨b,rfl⟩ := pb
 obtain ⟨c,rfl⟩ := pc
 obtain ⟨d,rfl⟩ := pd
 obtain ⟨e,rfl⟩ := pe
 obtain ⟨f,rfl⟩ := pf
 obtain ⟨g,rfl⟩ := pg
 obtain ⟨h,rfl⟩ := ph
 let m:=if t=1 then 2 else 1
 have mm : m≠t ∧ 0<m ∧ m<64 := by unfold m;split <;>omega
 have nz {A : F[X]} {n:ℕ} (bd:A.natDegree=n) (pos:0<n) : A≠0 := by
  intro x;rw [x,natDegree_zero] at bd;omega
 have sep : Function.Injective (fun j:Fin 9 =>
  ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,w.natDegree,z.natDegree,
    ((Polynomial.X:F[X])^(k+m)).natDegree] j%256) := by
   rw [dp,dq,dr,ds,du,dv,dw,dz,natDegree_X_pow]
   let T : Fin 9 → ℕ := ![0,128,64,t,192,128+t,64+t,192+t,m]
   have ih : Function.Injective T := by
    clear * - tp tl mm
    let q : Fin 9 → ℕ := ![0,2,1,0,3,2,1,3,0]
    let r : Fin 9 → ℕ := ![0,0,0,t,0,t,t,t,m]
    let g : Fin 9 → Fin 3 := ![0,0,0,1,0,1,1,1,2]
    have hqr : ∀ a : Fin 9, T a = 64 * q a + r a ∧ r a < 64 := by
     intro a; fin_cases a <;> dsimp [T, q, r] <;> omega
    have hgi : ∀ a : Fin 9, r a = match g a with | 0 => 0 | 1 => t | 2 => m := by
     intro a; fin_cases a <;> rfl
    have hrm : ∀ a b : Fin 3, (match a with | 0 => 0 | 1 => t | 2 => m) = (match b with | 0 => 0 | 1 => t | 2 => m) → a = b := by
     intro a b hab; fin_cases a <;> fin_cases b <;> dsimp at hab <;> first | rfl | omega
    have hpair : Function.Injective (fun a : Fin 9 => (g a, q a)) := by decide
    intro x y h
    have hx := hqr x; have hy := hqr y
    have hq : q x = q y := by omega
    have hrr : r x = r y := by omega
    exact hpair (Prod.ext (hrm (g x) (g y) (by rw [← hgi x, ← hgi y, hrr])) hq)
   have bd (x:Fin 9):T x < 256 := by fin_cases x <;> simp [T] <;> omega
   have eq : ![k,k+128,k+64,k+t,k+192,k+128+t,k+64+t,k+192+t,k+m]=
    fun j => k+T j := by funext j;fin_cases j <;> simp [T,add_assoc]
   intro i j h
   rw [eq] at h
   change (k+T i)%256=(k+T j)%256 at h
   have := bd i
   have := bd j
   apply ih
   omega
 obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ :=
  indep9 a b c d e f g h 0 p q r s u v w z _ ⟨pn,nz dq (by omega),nz dr (by omega),nz ds (by omega),
    nz du (by omega),nz dv (by omega),nz dw (by omega),nz dz (by omega),pow_ne_zero _ X_ne_zero⟩
    sep (by simp [he])
 simp

private theorem gram31 {A M E L T a D j : F[X]} {v:ℕ} (en:E≠0)
 (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dA:A.natDegree=E.natDegree+64) (dM:M.natDegree=2*E.natDegree+v)
 (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
 (vp:0<v) (vl:v<64) :
 Free (E^3) (L*E^3) (A*E^2) (M*E)
  (L*A*E^2+a*T*E^3) (L*M*E+D*T*E^3) (A*M-a*D*T*E^3)
  (L*(A*M)+a*T*M*E+D*T*A*E^2+a*D*L*T*E^3-a*D*j*T*E^3) := by
 have nz {B : F[X]} {n:ℕ} (bd:B.natDegree=n) (pos:0<n) : B≠0 := by
  intro x;rw [x,natDegree_zero] at bd;omega
 have ln := nz dl (by decide)
 have an := nz dA (by omega)
 have mn := nz dM (by omega)
 have e2 := pow_ne_zero 2 en
 have e3 := pow_ne_zero 3 en
 have f2 := natDegree_pow E 2
 have f3 := natDegree_pow E 3
 have am := natDegree_mul an mn
 have amn := mul_ne_zero an mn
 have r1 := natDegree_mul ln e3
 have r2 := natDegree_mul an e2
 have r3 := natDegree_mul mn en
 have r4 := natDegree_mul (mul_ne_zero ln an) e2
 have r5 := natDegree_mul (mul_ne_zero ln mn) en
 have r7 := natDegree_mul ln amn
 rw [natDegree_mul ln an] at r4
 rw [natDegree_mul ln mn] at r5
 have cost {u x : F[X]} {n m : ℕ} (hu:u.natDegree≤n) (hx:x.natDegree≤m) :
   (u*x).natDegree≤n+m := natDegree_mul_le.trans (Nat.add_le_add hu hx)
 have t4 := cost (cost da.le dt.le) f3.le
 have t5 := cost (cost dD.le dt.le) f3.le
 have t6 := cost (cost (cost da.le dD.le) dt.le) f3.le
 have t71 := cost (cost (cost da.le dt.le) dM.le) (le_refl E.natDegree)
 have t72 := cost (cost (cost dD.le dt.le) dA.le) f2.le
 have t73 := cost (cost (cost (cost da.le dD.le) dl.le) dt.le) f3.le
 have t74 := cost (cost (cost (cost da.le dD.le) dj.le) dt.le) f3.le
 refine baseFree (k:=3*E.natDegree) (t:=v) e3 f3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ vp vl
 · omega
 · omega
 · omega
 · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
 have a1 := natDegree_add_eq_left_of_natDegree_lt (show (a*T*M*E).natDegree < (L*(A*M)).natDegree by omega)
 have a2 := natDegree_add_eq_left_of_natDegree_lt
    (show (D*T*A*E^2).natDegree < (L*(A*M)+a*T*M*E).natDegree by omega)
 have a3 := natDegree_add_eq_left_of_natDegree_lt
    (show (a*D*L*T*E^3).natDegree < (L*(A*M)+a*T*M*E+D*T*A*E^2).natDegree by omega)
 rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
 omega


private def uAoA (E L P Q : F[X]) : Prop :=
 ∀ ⦃x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : F[X]⦄,
   udn x₀ → udn x₁ → udn x₂ → udn x₃ →
   udn y₀ → udn y₁ → udn y₂ → udn y₃ →
   (x₀+y₀*L)*E^3+(x₁+y₁*L)*P*E^2+(x₂+y₂*L)*Q*E+(x₃+y₃*L)*P*Q=0 →
   x₀=0∧x₁=0∧x₂=0∧x₃=0∧y₀=0∧y₁=0∧y₂=0∧y₃=0

private theorem uCbu {A M E L T a D j k : F[X]} {v:ℕ} (en:E≠0)
 (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dA:A.natDegree=E.natDegree+64) (dM:M.natDegree=2*E.natDegree+v)
 (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
 (vp:0<v) (vl:v<64) (pa:udn a) (pD:udn D) (pj:udn j) (pk:udn k)
 (ll:L^2=T+j*L+k) : uAoA E L (A+a*L*E) (M+D*L*E^2) := by
 intro x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ he
 have gram := gram31 en dl dt dA dM da dD dj vp vl
 have aq := Pmul pa q₃
 have dq := Pmul pD q₃
 have ad := Pmul pa pD
 have z := Padd (Padd (Padd (Pmul pa q₁) (Pmul pD q₂)) (Pmul ad p₃))
    (Pmul (Pmul ad pj) q₃)
 have w := Padd (Padd (Padd (Pmul pa p₁) (Pmul pD p₂)) q₀) (Pmul (Pmul ad pk) q₃)
 have ans := gram (Padd p₀ (Pmul z pk)) (Padd w (Pmul z pj))
  (Padd p₁ (Pmul dq pk)) (Padd p₂ (Pmul aq pk))
  (Padd (Padd q₁ (Pmul pD p₃)) (Pmul dq pj))
  (Padd (Padd q₂ (Pmul pa p₃)) (Pmul aq pj))
  p₃ q₃ (by
   linear_combination he -
    ((a*y₁+D*y₂+a*D*x₃+a*D*j*y₃)*E^3 +
    y₃*(a*M*E+D*A*E^2+a*D*L*E^3))*ll)
 obtain ⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩ := ans
 simp only [mul_zero,zero_mul,add_zero] at z2 z3 z4 z5
 simp only [z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1
 exact ⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩

private theorem uDjW {E L P Q R b c g u : F[X]}
 (nst : uAoA E L P Q) (bn : b≠0) (pb : udn b) (pc : udn c)
 (pg : udn g) (pu : udn u)
 (eqP : P=R-c*E) (eqQ : Q=b*R^2-g*R*E+(g*c-b*u)*E^2) :
 uvA.u56 E R L := by
 intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ he
 let x₀:=a₀^256
 let x₁:=a₁^256
 let x₂:=a₂^256
 let x₃:=a₃^256
 let y₀:=b₀^256
 let y₁:=b₁^256
 let y₂:=b₂^256
 let y₃:=b₃^256
 have src : (x₀+y₀*L)*E^3+(x₁+y₁*L)*R*E^2+(x₂+y₂*L)*R^2*E+(x₃+y₃*L)*R^3=0 := by
  unfold x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃
  linear_combination he
 clear he
 have pw (x : F[X]) : udn (x^256) := ⟨_,rfl⟩
 have mx := Psub (Pmul pg pc) (Pmul pb pu)
 have gb := Padd pg (Pmul pc pb)
 have ms := Padd mx (Pmul pc pg)
 have bb := Pmul pb pb
 have f₃ : udn (b*x₃) := Pmul pb (pw _)
 have f₂ : udn (b*x₂+(g+c*b)*x₃) := Padd (Pmul pb (pw _)) (Pmul gb (pw _))
 have f₁ := Psub (Padd (Pmul bb (pw a₁)) (Pmul pg f₂)) (Pmul ms f₃)
 have f₀ := Padd (Psub (Padd (Pmul bb (pw a₀)) (Pmul pc f₁)) (Pmul mx f₂))
     (Pmul (Pmul pc mx) f₃)
 have g₃ : udn (b*y₃) := Pmul pb (pw _)
 have g₂ : udn (b*y₂+(g+c*b)*y₃) := Padd (Pmul pb (pw _)) (Pmul gb (pw _))
 have g₁ := Psub (Padd (Pmul bb (pw b₁)) (Pmul pg g₂)) (Pmul ms g₃)
 have g₀ := Padd (Psub (Padd (Pmul bb (pw b₀)) (Pmul pc g₁)) (Pmul mx g₂))
     (Pmul (Pmul pc mx) g₃)
 have resp := nst f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ (by
  rw [eqP,eqQ]
  change (a₀^256 + b₀^256*L)*E^3+(a₁^256+b₁^256*L)*R*E^2+
    (x₂+y₂*L)*R^2*E+(x₃+y₃*L)*R^3=0 at src
  linear_combination b*b*src)
 obtain ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩ := resp
 simp only [x₂,x₃,y₂,y₃,bn,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A3 B3
 simp only [x₂,x₃,y₂,y₃,A3,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A2 B2
 simp only [x₂,x₃,y₂,y₃,A2,A3,B2,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A1 B1
 simp only [x₂,x₃,y₂,y₃,A1,A2,A3,B1,B2,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A0 B0
 exact ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩


theorem uAz6 {E L T R V W a b c d g h u j k : F[X]} {v:ℕ}
 (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree≤2*E.natDegree)
 (vp:0<v) (vl:v<64) (bn:b≠0) (Dn:b*h-g≠0)
 (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
 (dh:h.natDegree=0) (dj:j.natDegree=0)
 (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k)
 (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h) (pu:udn u)
 (ll:L^2=T+j*L+k)
 (rv:R=V+(a*L+b*T+c)*E)
 (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2) :
 uvA.u56 E R L := by
 let A := V+b*T*E
 let M := (b*h-g)*V*E+b*W
 let D := b*d-g*a
 have nd {p q : F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0) : (p*q).natDegree=0 :=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
 have sub {p q : F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0) : (p-q).natDegree=0 :=
    Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
 have nD : D.natDegree=0 := sub (nd db dd) (nd dg da)
 have tn : T≠0 := by intro z;rw [z,natDegree_zero] at dt;omega
 have vn : V≠0 := by intro z;rw [z,natDegree_zero] at dv;omega
 have dA : A.natDegree=E.natDegree+64 := by
  have t := natDegree_mul (mul_ne_zero bn tn) en
  rw [natDegree_mul bn tn] at t
  unfold A
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]
  omega
 have dM : M.natDegree=2*E.natDegree+v := by
  have t := natDegree_mul (mul_ne_zero Dn vn) en
  rw [natDegree_mul Dn vn,sub (nd db dh) dg] at t
  have u := natDegree_mul_le (p:=b) (q:=W)
  unfold M
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
 have base := uCbu en dl dt dA dM da nD dj vp vl pa
   (Psub (Pmul pb pd) (Pmul pg pa)) pj pk ll
 apply uDjW base bn pb pc pg pu
 · unfold A
   rw [rv]
   ring
 · unfold M D
   rw [rw0,rv]
   ring

end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

private theorem drop62 (A B : F[X]) (hb:0<B.natDegree) :
    ∃ K:F[X], K.natDegree=0 ∧ (A-K*B).natDegree≤A.natDegree ∧ (A-K*B).natDegree≠B.natDegree ∧
       ((A-K*B)=A ∨ (A-K*B).natDegree<B.natDegree) := by
  by_cases eq:A.natDegree=B.natDegree
  · let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at hb;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,←eq,coeff_natDegree,eq,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree≤A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans eq.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h
      rw[←h,coeff_natDegree,leadingCoeff_eq_zero] at r
      rw [r,natDegree_zero] at h
      omega
    exact ⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact ⟨0,by simp,by simp,by simpa using eq,Or.inl (by simp)⟩

private theorem uAt4 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree<B.natDegree) :
    ∃ K J:F[X], K.natDegree=0 ∧ J.natDegree=0 ∧ (A-K*B-J*D).natDegree≤A.natDegree ∧
       (A-K*B-J*D).natDegree≠B.natDegree ∧ (A-K*B-J*D).natDegree≠D.natDegree := by
  obtain ⟨K,k,kl,kn,_⟩:=drop62 A B hb
  obtain ⟨J,j,jl,jn,t⟩:=drop62 (A-K*B) D hd
  refine ⟨K,J,k,j,jl.trans kl,?_,jn⟩
  rcases t with t | t
  · rw[t];exact kn
  omega

theorem uAt5 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree≠B.natDegree) :
    ∃ K J:F[X], K.natDegree=0 ∧ J.natDegree=0 ∧ (A-K*B-J*D).natDegree≤A.natDegree ∧
       (A-K*B-J*D).natDegree≠B.natDegree ∧ (A-K*B-J*D).natDegree≠D.natDegree := by
  rcases lt_or_gt_of_ne h with lt|gt
  · exact uAt4 A B D hb hd lt
  obtain ⟨J,K,j,k,t,b,d⟩:=uAt4 A D B hd hb gt
  refine ⟨K,J,k,j,?_⟩
  rw[sub_right_comm]
  exact ⟨t,d,b⟩

theorem u6g [IsAlgClosed F] {A:F[X]} (d:A.natDegree=0) : udn A := by
  rw [eq_C_of_natDegree_eq_zero d]
  obtain ⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq (A.coeff 0) (n:=256) (by decide)
  exact ⟨C q, by rw [←map_pow,e]⟩

private theorem low32 (η:BF64 →+* F) {e p K A B J:F[X]}
    (he:0<e.natDegree) (cop:IsCoprime p e)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p-K*e)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)
    (low:W.natDegree<e.natDegree):
    C (η coh62)+B=0 ∧ C (η cog62)+A≠0 ∧ e.natDegree<V.natDegree := by
  obtain ⟨U,R,rl,eq⟩:=uASy e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[←eq,z,zero_add]⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η coh62)+B
  let P:=linear η coW62+U^2-C (η coh62)*U-A*linear η coT62-B*(linear η coV62+U-K)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,←eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η coh62):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η coW62+C (η coh62)*linear η coV62+A*linear η coT62+(J+B*K)+U^2=0:=by
    unfold P at pz
    rw[eb] at pz ⊢
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])
  have lowj:(J+B*K).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_add_le _ _).trans (max_le j.le (natDegree_mul_le.trans (by omega))))
  obtain ⟨n,t⟩:=uCWF η A (J+B*K) a lowj U q
  refine ⟨hz,n,?_⟩
  have deg:0<(linear η coV62+U-K).natDegree:=by
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact t
  have pn:linear η coV62+U-K≠0:=by intro z;rw[z,natDegree_zero] at deg;omega
  have dm:=natDegree_mul en pn
  have ve:V=e*(linear η coV62+U-K)+R:=by
    rw[v,←eq];ring
  rw[ve,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega

private theorem uDcv (η:BF64 →+* F) (A:F[X]) (ha:A.natDegree=0) :
    let P:=(linear η coV62)^2-A*linear η coT62
    P.natDegree≤32 ∨ 64≤P.natDegree:=by
  intro P
  by_cases h:P.natDegree≤32
  · exact Or.inl h
  right
  have nz:P≠0:=by intro eq;rw[eq,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  have se:(linear η coV62)^2=linear η (ucw.sq coV62):=by
    unfold linear;rw[lsq]
  have s:Sparse P:=by
    intro n hn nn
    unfold P at nn
    rw[se,coeff_sub,eq_C_of_natDegree_eq_zero ha,coeff_C_mul] at nn
    by_cases x:(linear η (ucw.sq coV62)).coeff n=0
    · exact ueW η coT62 n hn (by intro t;rw[x,t,mul_zero,sub_zero] at nn;contradiction)
    exact ueW _ _ _ hn x
  obtain ⟨j,hj⟩:=s _ (by omega) k
  obtain l|l:=le_or_gt j 5
  · have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6≤j by omega)
  omega

private theorem uAp5 (η:BF64 →+* F) {e p K A B J:F[X]}
    (en:e≠0) (gap:p.natDegree=e.natDegree+32)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p-K*e)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)
    (d:W.natDegree<2*e.natDegree+64) (q:V.natDegree≤e.natDegree):
    W.natDegree≤2*e.natDegree+32:=by
  let P:=(linear η coV62)^2-A*linear η coT62
  let R:=e^2*linear η coW62+(V+K*e)^2-C (η coh62)*p*e-B*(V*e)-J*e^2
  have id:W=P*e^2+R:=by
    unfold P R
    rw[w,v,sub_add_cancel,add_pow_char _ _ 2]
    linear_combination -(linear η coV62*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have dw:(linear η coW62).natDegree≤16:=ujC η coW62 4 (by decide)
  have de:=natDegree_pow e 2
  have d1:(K*e).natDegree≤e.natDegree:=natDegree_mul_le.trans (by omega)
  have d2:(V+K*e).natDegree≤e.natDegree:=(natDegree_add_le _ _).trans (max_le q d1)
  have dr:R.natDegree≤2*e.natDegree+32:=by
    unfold R
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    · rw[natDegree_pow];omega
    · exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    · exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases uDcv η A a with x|x
  · change P.natDegree≤32 at x
    rw[id]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) dr)
  change 64≤P.natDegree at x
  have pn:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have d3:=natDegree_mul pn (pow_ne_zero 2 en)
  rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega

theorem uDih [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:max e.natDegree p.natDegree ≤ 55) (gap:p.natDegree=e.natDegree+32) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) ∨
      (12288≤256*p.natDegree ∧ uvA.u56 e (e*linear η high6+p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=uASq η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  obtain ⟨K,dK,dv,nv,_⟩:=drop62 (e*V₀+p) e he
  let V:=e*V₀+p-K*e
  change V.natDegree≠e.natDegree at nv
  have dv1:V.natDegree≤e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) gap.le))
  have vn:V≠0:=by
    intro vz
    have nd:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let W₁:=e^2*W₀+p^2-h*p*e
  have ds:W₁.natDegree≤2*e.natDegree+64:=by
    unfold W₁
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=drop62 W₁ (T*e^2) (by omega)
  have dw1:(W₁-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 (W₁-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=W₁-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt dw1
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have nd:e∣p^2:=⟨-e*W₀+h*p+A*T*e+B*V+J*e,by unfold W W₁ at wz;linear_combination wz⟩
    have uni:=cop.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv:V=e*linear η coV62+p-K*e:=by rw[←eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2:=by
    rw[←eW,←eh,←eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e^2:=by
    unfold W W₁ V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (h+B):=u2Q ph (u6g dB)
  have pg':udn (g+A):=u2Q pg (u6g dA)
  have pc':udn (c+K):=u2Q pc (u6g dK)
  have pu':udn (u+J+h*K):=u2Q (u2Q pu (u6g dJ)) (uAiU ph (u6g dK))
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  · left
    have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
      by_cases q:V.natDegree≤e.natDegree
      · have:=uAp5 η en gap dK dA dB dJ V W pv pw nw q;omega
      omega
    exact uBAw en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      an bn da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
  right
  obtain ⟨hz,gn,q⟩:=low32 η he cop dK dA dB dJ V W pv pw (by omega)
  rw[←eh] at hz
  rw[←eg] at gn
  have D:b*(h+B)-(g+A)≠0:=by rw[hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
  refine ⟨by omega,?_⟩
  exact uAz6 (v:=V.natDegree-e.natDegree) en dl dt (V:=V) (W:=W) (by omega)
    (by omega) (by omega) (by omega) bn D da db dd dg' dh' dj pa pb pj pk pc' pd pg' ph' pu' ll rv rw0

end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Tall

section UnitNarrow62Sixteen
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

private def uAVq {K : Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ w₅ : K) :=
 ((((w₀^2+h^2*w₁)^2+h^6*w₂)^2+h^14*w₃)^2+h^30*w₄)^2+h^62*w₅

private def at16 (i:ℕ) :=
 cob62^2 * atIndex coW62 i + cob62*(cog62+cob62*coh62)*atIndex coV62 i

private def at16Fast (i : ℕ) : BF64 :=
  FastBF64.fastMul (FastBF64.fastSq cob62) (atIndex coW62 i) +
  FastBF64.fastMul (FastBF64.fastMul cob62 (cog62 + FastBF64.fastMul cob62 coh62)) (atIndex coV62 i)
private theorem at16Fast_eq (i : ℕ) : at16Fast i = at16 i := by
  simp only [at16Fast, at16, FastBF64.fastMul_eq, FastBF64.fastSq_eq]
private def uAVqFast (h w₀ w₁ w₂ w₃ w₄ w₅ : BF64) : BF64 :=
  let h2 := FastBF64.fastSq h; let h4 := FastBF64.fastSq h2; let h6 := FastBF64.fastMul h4 h2
  let h8 := FastBF64.fastSq h4; let h14 := FastBF64.fastMul h8 h6; let h16 := FastBF64.fastSq h8
  let h30 := FastBF64.fastMul h16 h14; let h32 := FastBF64.fastSq h16; let h62 := FastBF64.fastMul h32 h30
  let t1 := FastBF64.fastSq w₀ + FastBF64.fastMul h2 w₁
  let t2 := FastBF64.fastSq t1 + FastBF64.fastMul h6 w₂
  let t3 := FastBF64.fastSq t2 + FastBF64.fastMul h14 w₃
  let t4 := FastBF64.fastSq t3 + FastBF64.fastMul h30 w₄
  FastBF64.fastSq t4 + FastBF64.fastMul h62 w₅
private theorem uAVqFast_eq (h w₀ w₁ w₂ w₃ w₄ w₅ : BF64) :
    uAVqFast h w₀ w₁ w₂ w₃ w₄ w₅ = uAVq h w₀ w₁ w₂ w₃ w₄ w₅ := by
  simp only [uAVqFast, uAVq, FastBF64.fastMul_eq, FastBF64.fastSq_eq]; ring
private theorem uBUb :
 uAVq cog62 (at16 0) (at16 1) (at16 2) (at16 3) (at16 4) (at16 5) ≠ 0 := by
 rw [← uAVqFast_eq, ← at16Fast_eq 0, ← at16Fast_eq 1, ← at16Fast_eq 2, ← at16Fast_eq 3, ← at16Fast_eq 4, ← at16Fast_eq 5]
 decide +kernel

private theorem uD0t (h x₀ x₁ x₂ x₃ x₄ : F) :
 uAVq h (h*x₀) (x₀^2+h*x₁) (x₁^2+h*x₂) (x₂^2+h*x₃) (x₃^2+h*x₄) (x₄^2)=0 := by
 unfold uAVq
 have h1 : (h*x₀)^2+h^2*(x₀^2+h*x₁)=h^3*x₁ := by
  rw [mul_pow,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h2 : (h^3*x₁)^2+h^6*(x₁^2+h*x₂)=h^7*x₂ := by
  rw [mul_pow,←pow_mul,show 3*2=6 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h3 : (h^7*x₂)^2+h^14*(x₂^2+h*x₃)=h^15*x₃ := by
  rw [mul_pow,←pow_mul,show 7*2=14 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h4 : (h^15*x₃)^2+h^30*(x₃^2+h*x₄)=h^31*x₄ := by
  rw [mul_pow,←pow_mul,show 15*2=30 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,h4,mul_pow,←pow_mul,show 31*2=62 by decide,CharTwo.add_self_eq_zero]

private theorem uCb3 (η : BF64 →+* F) (A : F[X]) (da : A.natDegree≤16)
    {H:F[X]} (eq:C (η cob62)*H=C (η cog62)) :
 0 < (linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A).natDegree := by
 by_contra! lo
 let auxA:=C (η cob62)*A
 have dz:auxA.natDegree≤16:=(natDegree_C_mul_le _ _).trans da
 have k:=natDegree_mul_le (p:=(C (η cob62))^2)
   (q:=linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)
 rw[natDegree_pow,natDegree_C] at k
 have v:(C (η cob62))^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)=
    C (η (cob62^2))*linear η coW62+C (η (cob62*(cog62+cob62*coh62)))*linear η coV62+auxA^2+C (η cog62)*auxA := by
   simp only[auxA,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add]
   rw[←eq]
   ring
 rw[v] at k
 have step (n : ℕ) : η (at16 n) = (auxA^2).coeff (2^n) + η cog62*auxA.coeff (2^n) := by
  have hi := coeff_eq_zero_of_natDegree_lt (n:=2^n) (k.trans_lt (by have := (show 0 < (2:ℕ)^n by positivity);omega))
  rw [coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,uek,uek] at hi
  rw [at16,map_add,map_mul,map_mul]
  rw[add_assoc] at hi
  exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
 have no := (map_ne_zero η).mpr uBUb
 simp only [uAVq,map_add,map_mul,map_pow,step,uAry] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (dz.trans_lt (show 16<32 by decide))]
 exact uD0t _ _ _ _ _ _

theorem uBkm (η : BF64 →+* F) {e p:F[X]} (he : 0<e.natDegree)
    (dp : p.natDegree ≤ e.natDegree+16) {H:F[X]} (eq:C (η cob62)*H=C (η cog62)) :
 2*e.natDegree < (e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e).natDegree := by
 obtain ⟨A,B,bl,ef⟩ := uASy e p he
 have en : e≠0 := by intro z;rw [z,natDegree_zero] at he;omega
 have da := uBCZ A B e p _ en dp bl.le ef
 have o := uCb3 η A da eq
 have nz : linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A ≠0 := by
  intro z;rw [z,natDegree_zero] at o;omega
 have h := natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have b0:η cob62≠0:=(map_ne_zero η).mpr (by decide +kernel)
 have d:=congrArg natDegree eq
 rw[natDegree_C_mul b0,natDegree_C] at d
 have t : (B^2-H*B*e).natDegree≤2*e.natDegree := by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
 have eq' : e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e=
   e^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)+(B^2-H*B*e) := by
  rw [← ef,add_pow_char _ _ 2];ring
 rw [eq',natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega

end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw uoI
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section


private theorem low16 (η:BF64 →+* F) {e p B J:F[X]}
    (he:0<e.natDegree) (cop:IsCoprime p e)
    (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2) :
    e.natDegree≤W.natDegree := by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=uASy e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[←eq,z,zero_add]⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η coh62)+B
  let P:=linear η coW62+U^2-C (η coh62)*U-B*(linear η coV62+U)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,←eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η coh62):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η coW62+C (η coh62)*linear η coV62+0*linear η coT62+J+U^2=0:=by
    unfold P at pz
    rw[eb] at pz
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])

  have ds : (U^2).derivative=0 := by
    rw [pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de := congrArg derivative q
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
    derivative_C,add_zero,map_zero] at de
  apply uBNv η 0 natDegree_zero _ de
  rw [add_zero,←map_mul,←map_mul,←map_sub,←map_sub]
  exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw [CharTwo.sub_eq_add];decide +kernel))

theorem uDPm [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (_hi:max e.natDegree p.natDegree ≤ 55) (gap:p.natDegree=e.natDegree+16) :
    uvA.Independent e (e*linear η high6+p) (linear η low6) ∨
      (12288≤256*p.natDegree ∧ uvA.u56 e (e*linear η high6+p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=uASq η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2

  let V:=e*V₀+p
  have nz : V₀≠0 := by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv : V.natDegree=e.natDegree+32 := by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let W₁:=e^2*W₀+p^2-h*p*e
  have ds:W₁.natDegree≤2*e.natDegree+32:=by
    unfold W₁
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))

  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=uAt5 W₁ (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=W₁-B*(V*e)-J*e^2
  have nw:W.natDegree≤2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have pv:V=e*linear η coV62+p:=by rw[←eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2:=by
    rw[←eW,←eh]
  have low:=low16 η he cop dB dJ V W pv pw
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W W₁ V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':udn (h+B):=u2Q ph (u6g dB)
  have pu':udn (u+J):=u2Q pu (u6g dJ)
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  · left
    exact uBAw en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  right
  have D:b*(h+B)-g≠0:=by
    intro z
    have eq:=sub_eq_zero.mp z
    rw[eb,eg] at eq
    have big':=uBkm η he gap.le eq
    have eq' : e^2*linear η coW62+p^2-C (η coh62)*p*e-((h+B)-C (η coh62))*(e*linear η coV62+p)*e =
        W+J*e^2 := by rw[←eh,pw,pv,←eh];ring
    rw [eq'] at big'
    have t:(W+J*e^2).natDegree≤2*e.natDegree:=
      (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    omega
  refine ⟨by omega,?_⟩
  exact uAz6 en dl dt dv (W:=W) (by omega) (by decide) (by decide)
    bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0

end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Sixteen

section UnitNarrow62
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw uoI
open scoped BigOperators Classical
noncomputable section
namespace umz
variable {F : Type} [Field F]

section StratumAndPrice62
variable [CharP F 2]

variable {S : Source F} {p : F[X]} (η : BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
attribute [local irreducible] linear

theorem uAds (f : Frame S 256 8192 Hi Lo p)
    (k c n r M : ℕ)
    (cc : max S.e.natDegree p.natDegree ≤ c)
    (pos : 0 < r) (low : r ≤ 256)
    (high : k + 8192 + n * S.U.natDegree < (M + 1) * r)
    (count : (c + k + 1) * r < (n + 1) * (2 * (k + 1)))
    (pass : ∀ A1 A0 : F[X], A1.natDegree ≤ k → A0.natDegree ≤ k →
      S.U ∣ A1 * Hi + A0 → A1 = 0 ∧ A0 = 0) : Cut S M := by
  have dh : (Hi).natDegree = 8192 := udv η high6 13 unA.1 unA.2
  obtain ⟨e0,e1⟩:=f.u4e dh (by decide) c cc
  obtain ⟨_, _, pu, pv⟩ := f.pack (le_refl _)
  have dv : (S.e ^ S.ℓ).natDegree ≤ S.U.natDegree := by rw [natDegree_pow, f.len, f.top]; omega
  let u := S.e ^ S.ℓ
  let B (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : F[X] :=
    Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val * u ^ z.1.val * S.U ^ (n - z.1.val)
  have pk (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : Packed S 1 (n * S.ℓ) (c + k) (B z) := by
    have p1 : Packed S 1 0 c (Hi ^ z.2.1.val) := by
      have hz : z.2.1.val = 0 ∨ z.2.1.val = 1 := by omega
      rcases hz with h0 | h1
      · rw [h0, pow_zero]; exact e0
      · rw [h1, pow_one]; exact e1
    have p2 : Packed S 1 0 (c + k) (Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by have := z.2.2.isLt; omega)
    have q := (p2.mul (pv.pow z.1.val)).mul (pu.pow (n - z.1.val))
    simp only [mul_zero, add_zero, zero_add] at q
    rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)] at q
    exact q
  have top (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : (B z).natDegree ≤ k + 8192 + n * S.U.natDegree := by
    have d1 : z.2.1.val ≤ 1 := by omega
    have d2 : z.2.2.val ≤ k := by have := z.2.2.isLt; omega
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    refine Nat.add_le_add ?_ ?_
    · apply natDegree_mul_le.trans
      rw [natDegree_pow, dh, natDegree_X_pow]
      omega
    · have h1 : (u ^ z.1.val).natDegree ≤ z.1.val * S.U.natDegree := by
        rw [natDegree_pow]; exact Nat.mul_le_mul_left _ dv
      have h2 : (S.U ^ (n - z.1.val)).natDegree ≤ (n - z.1.val) * S.U.natDegree := by
        rw [natDegree_pow]
      apply le_trans (Nat.add_le_add h1 h2)
      rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)]
  have inj (w : Fin (n + 1) × Fin 2 × Fin (k + 1) → F) (ne : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let rA (j : Fin (n + 1)) (b : Fin 2) : F[X] := row (fun t => w (j, b, t))
    let W (j : Fin (n + 1)) : F[X] := rA j 1 * Hi + rA j 0
    have hW (j : Fin (n + 1)) (hd : S.U ∣ W j) : rA j 1 = 0 ∧ rA j 0 = 0 :=
      pass (rA j 1) (rA j 0) (row_deg _) (row_deg _) hd
    have hpass (j : Fin (n + 1)) (hd : S.U ∣ W j) : W j = 0 := by
      obtain ⟨h1, h0⟩ := hW j hd
      simp [W, h1, h0]
    intro zero
    have hsum : (∑ j : Fin (n + 1), W j * u ^ j.val * S.U ^ (n - j.val)) = 0 := by
      rw [← zero, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have mk (b : Fin 2) :
          (∑ t : Fin (k + 1), C (w (j, b, t)) * B (j, b, t)) =
            rA j b * Hi ^ b.val * u ^ j.val * S.U ^ (n - j.val) := by
        unfold rA row
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B; ring
      rw [mk 0, mk 1]
      unfold W; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]; ring
    have z := uk4.layers f.un f.redU n W hpass hsum
    apply ne
    funext ⟨j, b, t⟩
    obtain ⟨h1, h0⟩ := hW j (by rw [z j]; exact dvd_zero _)
    fin_cases b
    · exact row_zero _ h0 t
    · exact row_zero _ h1 t
  have nc : (c + k + 1) * r < Fintype.card (Fin (n + 1) × Fin 2 × Fin (k + 1)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using count
  obtain ⟨g, gn, dg, w⟩ := interpolateWith S B 1 (n * S.ℓ) (c + k) r _ pk top inj (by rw [f.len]; exact low) nc
  exact ⟨r, pos, g, gn, dg.trans_lt high, w⟩

private theorem uDKt (y : ℕ) (lo : 2151 ≤ y) (dy : 256 ∣ y) (a : y ≠ 4096) (b : y ≠ 8192) :
    Function.Injective (fun z : Fin (1 + 1) × Fin (16 + 1) × Fin (0 + 1) × Fin (255 + 1) =>
      z.1.val * 8192 + z.2.1.val * y + z.2.2.1.val * 0 + z.2.2.2.val) := by
  have aux (i j i' j' x x' : ℕ) (li : i ≤ 1) (lxx : x ≤ 255) (lx : x' ≤ 255)
      (h : i * 8192 + j * y + x = i' * 8192 + j' * y + x') (li' : i' ≤ 1) : j ≤ j' := by
    by_contra! ne
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ne.le
    rw [hv, add_mul] at h
    have sm : v ≤ 3 := by
      by_contra! bad
      have bound : 4 * 2151 ≤ v * y := Nat.mul_le_mul bad lo
      omega
    have big : 1 ≤ v := by omega
    interval_cases v <;> omega
  rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
  simp only [Nat.mul_zero, add_zero] at eq
  have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
  have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
  rw [le_antisymm jj jj'] at eq
  ext <;> dsimp only <;> omega

theorem sep62 (f : Frame S 256 8192 Hi Lo p) : S.U.Separable := by
  have sq (q:F[X]) : (q^2).derivative=0 := by
    rw [pow_two, derivative_mul, mul_comm q, CharTwo.add_self_eq_zero]
  have hd (q:F[X]) : (q^256).derivative=0 := by
    rw [show (256:ℕ)=128*2 by decide,pow_mul,sq]
  have hl : (Lo).derivative=C (η (elt 15106501456131604877)) := by
    simp only [linear,low6,ucw.leval,RingHom.comp_apply,derivative_add,derivative_mul,
      derivative_C,derivative_X,sq,mul_zero,mul_one,zero_mul,zero_add,add_zero,map_zero]
  have hu : S.U.derivative=C (η (elt 15106501456131604877))*S.e^S.ℓ := by
    rw [f.eu,f.len,derivative_add,derivative_mul,hd,hd,hl,mul_zero,add_zero,add_zero]
  have zn : (elt 15106501456131604877) ≠ 0 := by decide +kernel
  have nn : η (elt 15106501456131604877) ≠ 0 := fun h=>zn (η.injective (h.trans (map_zero η).symm))
  change IsCoprime S.U S.U.derivative
  rw [hu]
  have u : IsUnit (C (η (elt 15106501456131604877)) : F[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr nn)
  obtain ⟨Q,hQ⟩ := (u.dvd : (C (η (elt 15106501456131604877)) : F[X]) ∣ 1)
  obtain ⟨a,b,e⟩ := f.redU
  refine ⟨a,b*Q,?_⟩
  linear_combination e-(b*S.e^S.ℓ)*hQ

theorem pass62 [IsAlgClosed F] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : ujy.Joint S R)
    (lo : 3200 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 9344)
    (k : ℕ) (kr : k + max S.e.natDegree p.natDegree < R.card)
    (ku : k + (8319 + 164*S.U.natDegree)/256 < S.U.natDegree)
    (A B : F[X]) (da : A.natDegree ≤ k) (db : B.natDegree ≤ k)
    (dvd : S.U ∣ A * Hi + B) : A = 0 ∧ B = 0 := by
  have u : ∀ x:F, S.U.eval x = 0 → (A * Hi + B).eval x = 0 := by
    obtain ⟨Q,eq⟩ := dvd
    intro x hx
    rw [eq,eval_mul,hx,zero_mul]
  have z : A * p + B * S.e = 0 := by
    apply ujy.vanish_on _ R
    · exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add da (le_max_right ..)))
        (natDegree_mul_le.trans (Nat.add_le_add db (le_max_left ..))))) kr
    intro x hx
    have j := (rt x hx).1
    have a := u x (rt x hx).2.1
    rw [f.ej,eval_add,eval_mul] at j
    rw [eval_add,eval_mul] at a
    rw [eval_add,eval_mul,eval_mul]
    linear_combination A.eval x*j+S.e.eval x*a-A.eval x*S.e.eval x*(Hi).eval x*CharTwo.two_eq_zero (R:=F)
  have zero : A = 0 := by
    by_contra an
    let T := S.U.roots.toFinset
    have card : T.card = S.U.natDegree := by
      rw [show T=S.U.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (nodup_roots (sep62 η f)),
        IsAlgClosed.card_roots_eq_natDegree]
    have good : ujy.Joint S (T \ A.roots.toFinset) := by
      intro x hx
      obtain ⟨xT, xA⟩ := Finset.mem_sdiff.mp hx
      have vx : S.U.eval x=0 := (mem_roots f.un).mp (Multiset.mem_toFinset.mp xT)
      have ax : A.eval x≠0 := fun h=>xA (Multiset.mem_toFinset.mpr ((mem_roots an).mpr h))
      have a := u x vx
      have j := congrArg (eval x) z
      rw [eval_add,eval_mul] at a
      rw [eval_add,eval_mul,eval_mul,eval_zero] at j
      refine ⟨?_, vx, ?_⟩
      · apply mul_left_cancel₀ ax
        rw [f.ej,eval_add,eval_mul,mul_zero]
        linear_combination j+S.e.eval x*a-B.eval x*S.e.eval x*CharTwo.two_eq_zero (R:=F)
      intro h
      obtain ⟨C0,D0,cd⟩:=f.redU
      have e0:=congrArg (eval x) cd
      rw [f.len,eval_add,eval_mul,eval_mul,vx,eval_pow,h,zero_pow (by decide),mul_zero,mul_zero,zero_add,eval_one] at e0
      exact zero_ne_one e0
    have c:=ujy.cut_card (unL.uAHQ η f lo hi) good
    have b:T.card ≤ (T \ A.roots.toFinset).card + A.roots.toFinset.card := Finset.card_le_card_sdiff_add_card
    have d:=A.roots.toFinset_card_le.trans (card_roots' A)
    omega
  rw [zero,zero_mul,zero_add] at z
  exact ⟨zero,(mul_eq_zero.mp z).resolve_right f.en⟩

theorem uC81 [IsAlgClosed F] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : ujy.Joint S R) (hi : S.U.natDegree ≤ 8192) :
    3 * R.card ≤ 4300 + S.U.natDegree := by
  have d:=f.top
  by_cases small : S.U.natDegree < 3200
  · have low : R.card ≤ S.U.natDegree := by
      by_contra! h
      exact f.un (ujy.vanish_on S.U R h (fun x hx => (rt _ hx).2.1))
    by_cases epos:0<S.e.natDegree
    · have c := ujy.cut_card (uk4.uAZf η f epos (by omega)) rt
      omega
    by_cases tiny : S.U.natDegree ≤ 2150
    · omega
    have e0:S.e.natDegree=0:=by omega
    have cc:0+max 0 p.natDegree≤32:=by omega
    obtain ⟨u,v⟩:=f.axes e0 (T:=S.U.natDegree) (by omega) cc
    have cut : Cut S ((8447 + 16 * S.U.natDegree) / 29) := by
      apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw [f.len]; decide)
      · exact uDKt _ (by omega) (by omega) (by omega) (by omega)
      · omega
      · decide
    have c:=ujy.cut_card cut rt
    omega
  by_contra! h
  by_cases sm : S.U.natDegree ≤ 4480
  · have c:=ujy.cut_card (unL.uAHQ η f (by omega) (by omega)) rt
    omega
  by_cases med : S.U.natDegree ≤ 7808
  · have cut := uAds η f 1500 31 130 255 ((9692+130*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f rt (by omega) (by omega) 1500 (by omega) (by omega))
    have c := ujy.cut_card cut rt
    omega
  have cut := uAds η f 2720 32 128 255 ((10912+128*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f rt (by omega) (by omega) 2720 (by omega) (by omega))
  have c := ujy.cut_card cut rt
  omega

theorem high62 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : ujy.Joint S R) (lo : 14208 ≤ S.U.natDegree) :
    3 * R.card ≤ 4550 + S.U.natDegree := by
  have d:=f.top
  by_cases hi:S.U.natDegree ≤ 17152
  · have c:=ujy.cut_card (uADQ.uBCB η f (by omega) hi) rt
    omega
  by_cases med:S.U.natDegree ≤ 20352
  · have hd:(Hi).natDegree=8192:=udv η high6 13 unA.1 unA.2
    have cut:=f.uDGl hd 2 1 800 80 5 ((17184+S.U.natDegree)/5)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have c:=ujy.cut_card cut rt
    omega
  have j:=f.jd
  have b:R.card ≤ S.J.natDegree:=by
    by_contra! h
    exact f.jn (ujy.vanish_on S.J R h (fun x hx=>(rt x hx).1))
  omega

theorem uAeU [IsAlgClosed F] {R : Finset F}
    (f : Frame S 256 8192 Hi Lo p) (rt : ujy.Joint S R) :
    3 * R.card ≤ 4550 + S.U.natDegree := by
  by_cases h:S.U.natDegree≤8192
  · have := uC81 η f rt h
    omega
  by_cases l:14208≤S.U.natDegree
  · exact high62 η f rt l
  have t:=f.top
  have lo:8192<S.U.natDegree:=by omega
  have hi:S.U.natDegree≤14080:=by omega
  have lo':8192 < max (256 * S.e.natDegree + 128) (256 * p.natDegree):=by omega
  have hi':max S.e.natDegree p.natDegree ≤ 55:=by omega
  have hd:(Hi).natDegree=8192:=udv η high6 13 unA.1 unA.2
  have cop:IsCoprime p S.e:=by
    obtain ⟨u,v,eq⟩:=f.red
    rw[f.ej] at eq
    refine ⟨u,u*Hi+v,?_⟩
    linear_combination eq
  by_cases d16:p.natDegree=S.e.natDegree+16
  · rcases uDPm η f.en cop lo' hi' d16 with a|⟨s,a⟩
    · exact uvA.price f rt hd lo.le hi a
    exact uvA.uBCA f rt hd (by omega) hi a
  by_cases d32:p.natDegree=S.e.natDegree+32
  · rcases uDih η f.en cop lo' hi' d32 with a|⟨s,a⟩
    · exact uvA.price f rt hd lo.le hi a
    exact uvA.uBCA f rt hd (by omega) hi a
  apply uvA.price f rt hd lo.le hi
  by_cases d8:p.natDegree=S.e.natDegree+8
  · exact uAuI η f.en cop lo' hi' d8
  exact uAz7 η f.en cop lo' (by omega) d8 d16 d32

theorem uAib [IsAlgClosed F] {R:Finset F} (f:Frame S 256 8192 Hi Lo p)
 (rt:ujy.Joint S R) (lo:12416<S.U.natDegree) (hi:S.U.natDegree<14976):
 8*R.card≤17312+2*S.U.natDegree ∨
 ((S.U.natDegree=256*S.e.natDegree+2048 ∨ S.U.natDegree=256*S.e.natDegree+4096) ∧
  7*R.card≤25794+S.U.natDegree) ∨ S.U.natDegree=256*S.e.natDegree+8192:=by
 have t:=f.top
 have hd:(Hi).natDegree=8192:=udv η high6 13 unA.1 unA.2
 by_cases eq:p.natDegree=S.e.natDegree+32
 ·right;right;omega
 by_cases gap:p.natDegree=S.e.natDegree+8 ∨ p.natDegree=S.e.natDegree+16
 ·have sep:S.U.natDegree=256*S.e.natDegree+2048 ∨ S.U.natDegree=256*S.e.natDegree+4096:=by omega
  have cut:=f.uCHt hd 3 58 1218 7 ((25794+S.U.natDegree)/7)
    (by omega) le_rfl sep (by decide) (by decide) (by omega) (by decide)
  have :=ujy.cut_card cut rt
  exact .inr (.inl ⟨sep,by omega⟩)
 left
 have cop:IsCoprime p S.e:=by
  obtain ⟨a,b,ab⟩:=f.red
  rw[f.ej] at ab
  refine ⟨a,a*Hi+b,?_⟩
  linear_combination ab
 apply uvA.uBCD f rt hd (by omega) (by omega)
 exact uAz7 η f.en cop (by omega) (by omega) (by omega) (by omega) eq

end StratumAndPrice62
end umz
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitNarrow62

section UnitZSimple60
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
section
theorem u6n (p:F[X]) (x:F) (hp':p.derivative≠0):
  p.rootMultiplicity x-1≤p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 ·omega
 ·have hdvd:(Polynomial.X-Polynomial.C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases hdvd with ⟨q,hq⟩
  have hpow:(Polynomial.X-Polynomial.C x)^k=(Polynomial.X-Polynomial.C x)^(k-1)*(Polynomial.X-Polynomial.C x):=by
   conv_lhs=> rw[← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have hderiv:(Polynomial.X-Polynomial.C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   ·refine ⟨C (k:F)*(Polynomial.X-Polynomial.C x).derivative*q, ?_⟩
    ring
   ·rw[hpow]
    exact ⟨(Polynomial.X-Polynomial.C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hp').mpr hderiv
theorem uAP5 (P:F[X]):P.derivative.derivative=0:=by
 have hddP:P.derivative.derivative=0:=by
  ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.coeff_zero]
  have hmul:((n:F)+1)*((n:F)+1+1)=0:=by
   have h2F:(2:F)=0:=CharTwo.two_eq_zero
   by_cases hev:n % 2=0
   ·have:((n+2:ℕ):F)=0:=by
     have hdiv:n+2=2*((n+2)/2):=by omega
     calc
      ((n+2:ℕ):F)=((2*((n+2)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+2)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1+1=((n+2:ℕ):F):=by push_cast;ring
    rw[hrew,this,mul_zero]
   ·have:((n+1:ℕ):F)=0:=by
     have hdiv:n+1=2*((n+1)/2):=by omega
     calc
      ((n+1:ℕ):F)=((2*((n+1)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+1)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
    rw[hrew,this,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    = P.coeff (n+1+1)*(((n:F)+1)*((n:F)+1+1)):=by push_cast;ring
   _=0:=by rw[hmul,mul_zero]
 exact hddP
end
section
theorem uAcz (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0∧p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[←mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
abbrev uARU (S:Source F) (η:BF64 →+* F) (p:F[X]):=
 Frame S 256 8192 (linear η high6) (linear η low6) p
theorem uA8i (η:BF64 →+* F) (u v M:F[X])
  (un:u≠0) (vn:v≠0) (red:IsCoprime u v)
  (sm:u.natDegree=v.natDegree+8192)
  (eq:M=linear η low6+(linear η high6)^(2^8)):
  ∃ (S:Source F) (p:F[X]),uARU S η p∧S.J=u∧S.e=v ∧
   S.U=M*v^(2^8)+u^(2^8):=by
 let Lp:=linear η low6
 let Hp:=linear η high6
 let p:=u+Hp*v
 let U:=M*v^(2^8)+u^(2^8)
 let S:Source F:=⟨v,u,U,2^8⟩
 have ej:u=Hp*v+p:=by
  unfold p
  linear_combination -(Hp*v)*CharTwo.two_eq_zero (R:=F[X])
 have eu:U=Lp*v^(2^8)+p^(2^8):=by
  unfold U p
  rw[eq,add_pow_char_pow _ _ 2,mul_pow]
  unfold Lp Hp
  ring
 have dt:Lp.natDegree=128:=udv η low6 7 (by decide) (by decide +kernel)
 have ln:Lp≠0:=by intro n;rw[n,natDegree_zero] at dt;omega
 have top:U.natDegree=max (256*v.natDegree+128) (256*p.natDegree):=by
  have d1:(Lp*v^(2^8)).natDegree=256*v.natDegree+128:=by
   rw[natDegree_mul ln (pow_ne_zero _ vn),dt,natDegree_pow,add_comm]
   rfl
  have d2:(p^(2^8)).natDegree=256*p.natDegree:=natDegree_pow _ _
  rw[eu]
  rcases lt_or_gt_of_ne (show (Lp*v^(2^8)).natDegree≠(p^(2^8)).natDegree by omega) with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt,d2,max_eq_right (by omega)]
  ·rw[natDegree_add_eq_left_of_natDegree_lt gt,d1,max_eq_left (by omega)]
 have nz:U≠0:=by intro n;rw[n,natDegree_zero] at top;omega
 have cop:IsCoprime U (v^(2^8)):=by
  have r:IsCoprime (u^(2^8)) (v^(2^8)):=red.pow
  obtain ⟨a,b,t⟩:=r
  refine ⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact ⟨S,p,⟨rfl,⟨8,rfl⟩,un,vn,nz,red,cop,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
  rfl,rfl,rfl⟩
theorem uCWd [IsAlgClosed F] (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (dn:D≠0) (jn:J≠0)
  (mn:M≠0) (nn:μ≠0)
  (small:B.natDegree≤424000)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8→hasseD (2^i) J D=0):
  ∃ (S:Source F) (p g:F[X]),uARU S η p∧g≠0 ∧
   J=g*S.J^(2^8)∧D=g*S.e^(2^8)∧S.U.natDegree+g.natDegree=B.natDegree:=by
 obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩:=pair_frob J D jn dn 8 zero
 have lo:(C μ*B).natDegree<(M*D).natDegree:=by
  rw[natDegree_C_mul nn,natDegree_mul mn dn,deg];omega
 have sz:u.natDegree=v.natDegree+8192:=by
  have deg':J.natDegree=(M*D).natDegree:=by
   rw[id,natDegree_add_eq_left_of_natDegree_lt lo]
  rw[natDegree_mul mn dn,hj,hd,natDegree_mul gn (pow_ne_zero _ un),
   natDegree_mul gn (pow_ne_zero _ vn),natDegree_pow,natDegree_pow,deg] at deg'
  norm_num at deg'
  omega
 obtain ⟨S,p,f,us,vs,hu⟩:=uA8i η u v M un vn cop sz eq
 have src:S.U*g=C μ*B:=by
  rw[hu]
  rw[hj,hd] at id
  linear_combination id+M*(g*v^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have degs:=congrArg natDegree src
 rw[natDegree_mul f.un gn,natDegree_C_mul nn] at degs
 exact ⟨S,p,g,f,gn,by rw[us,hj],by rw[vs,hd],degs⟩
def uAQv (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:uARU S η p) {R:Finset L},
   Joint S R → 8192<S.U.natDegree → 3*R.card≤4550+S.U.natDegree
theorem uCRU (L:Type) [Field L] [CharP L 2] [IsAlgClosed L] : uAQv L := by
 intro S η p f R rt _
 exact umz.uAeU η f rt
end
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.ujy
open umy ufC uqc
open Polynomial ucw ucG
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
section
theorem both60 (x:F) (J D:F[X]) (k:ℕ) (hn:hasseD k J D≠0):
  J.rootMultiplicity x+D.rootMultiplicity x≤(hasseD k J D).rootMultiplicity x+k:=by
 apply Nat.sub_le_iff_le_add.mp
 apply (le_rootMultiplicity_iff hn).mpr
 have loss (P:F[X]):(X-C x)^(P.rootMultiplicity x-k)∣hasseDeriv k P:=by
  obtain ⟨U,h⟩:=pow_rootMultiplicity_dvd P x
  have t:=u0x x U (P.rootMultiplicity x) k
  rwa [←h] at t
 apply dvd_add
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd D x) (loss J)
  rw[←pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd J x) (loss D)
  rw[←pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
private theorem uCc7 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:hasseD 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[←pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold hasseD at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),←mul_add] at hz
 have z:hasseD 2 D U=0:=by
  unfold hasseD
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
theorem uCWK (a j h d r n m v u w p:ℕ)
  (nn:n≤1) (mm:m≤1) (vv:v≤1) (tr:v=1→16≤h) (trJ:v=1→16≤j)
  (grad:2*a+10*u+j=5*w+12*n+8*m) (even:j%2=0) (dev:d%2=0)
  (clean:m=1→h=0→0<a) (other:m=0→h=0→uACo a j)
  (slim:n=0→m=0→h=1→0<j→a=0)
  (der:h+m≤d+1)
  (unit:m=0→h≤1→0<j→d=0)
  (hi:p≤4∨p=8∨p=16) (div:d=0→(p=8→8∣j)∧(p=16→16∣j)) (extra:p=16→d≠2)
  (direct:h+m<d→j=h+m) (loss:j+d≤r+p):
  20*j+1380*v≤60*a+160*n+260*m+80*h+25*r:=by
 have ph:p≤16:=by clear * - hi;omega
 by_cases hv:v=1
 ·have ht:=tr hv
  have hj:=trJ hv
  clear * - ht hj hv grad dev der loss ph
  by_cases eq:a+n+m=0
  ·have j5:5∣j:=⟨w-2*u,by omega⟩
   omega
  omega
 have vz:v=0:=by clear * - vv hv;omega
 by_cases met:m=1
 ·have paid:=clean met
  clear * - ph loss met paid vz
  by_cases hh:h=0
  ·specialize paid hh;omega
  omega
 have m0:m=0:=by clear * - met mm;omega
 by_cases jp:j=0
 ·clear * - vz jp;omega
 have pos:0<j:=by clear * - jp;omega
 by_cases h0:h=0
 ·have hd:=unit m0 (by omega) pos
  obtain ⟨d8,d16⟩:=div hd
  rcases other m0 h0 with ne|⟨dv,q,eq⟩
  ·clear * - vz ne;omega
  clear * - vz hi dv eq d8 d16 loss
  rcases hi with hp|hp|hp
  ·omega
  ·have h8:=d8 hp;omega
  ·have h16:=d16 hp;omega
 by_cases h1:h=1
 ·have hd:=unit m0 (by omega) pos
  obtain ⟨d8,d16⟩:=div hd
  have a0:=fun e=>slim e m0 h1 pos
  clear * - vz grad nn h1 m0 hi a0 d8 d16 loss
  rcases hi with hp|hp|hp
  ·omega
  ·have h8:=d8 hp
   by_cases hn:n=0
   ·have:=a0 hn;omega
   omega
  ·have h16:=d16 hp
   by_cases hn:n=0
   ·have:=a0 hn;omega
   by_cases ha:a≤1
   ·interval_cases a <;> omega
   omega
 by_cases dt:h+m<d
 ·have hd:=direct dt;clear * - hd m0 vz;omega
 clear * - dt m0 vz h0 h1 hi extra loss der dev
 by_cases hp:p=16
 ·have:=extra hp;omega
 omega
private theorem uDz8 (P:F[X]) (x:F) (pn:P≠0) (zero:P.rootMultiplicity x=0):P.eval x≠0:=
 fun t=>Nat.ne_of_gt ((rootMultiplicity_pos pn).mpr t) zero
theorem uDbK [IsAlgClosed F] (a M J B H W:F[X]) (μ:F) (s₀ s tr:Finset F)
  (hn:H≠0) (bn:B≠0) (jn:J≠0) (dn:B.derivative≠0) (mn:μ≠0)
  (eq:J=M*B.derivative+C μ*B) (jd:J.derivative=0) (bo:B=H*uhp s)
  (grad:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+J.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (four:∀ x,4∣J.rootMultiplicity x)
  (hit:∀ x∈tr,16≤ H.rootMultiplicity x) (domain:∀ x∈tr,M.eval x=0)
  (clean:∀ x∈s,H.rootMultiplicity x=0→0<a.rootMultiplicity x)
  (other:∀ x∉s,H.rootMultiplicity x=0→uACo (a.rootMultiplicity x) (J.rootMultiplicity x))
  (slim:∀ x∉s₀,x∉s→H.rootMultiplicity x=1→0<J.rootMultiplicity x→a.rootMultiplicity x=0)
  (k:ℕ) (low:k<5) (nz:hasseD (2^k) J B.derivative≠0)
  (van:∀ i,i<k→hasseD (2^i) J B.derivative=0):
  20*J.natDegree+1380*tr.card≤60*a.natDegree+160*s₀.card+260*s.card+80*H.natDegree+
    25*(hasseD (2^k) J B.derivative).natDegree:=by
 let roots:=J.roots.toFinset ∪ tr
 let num (S:Finset F) (x:F):ℕ:=if x∈S then 1 else 0
 have numle (S:Finset F) (x:F):num S x≤1:=by unfold num;split<;>decide
 have pt (x:F) (_:x∈roots):20*J.rootMultiplicity x+1380*num tr x≤
    60*a.rootMultiplicity x+160*num s₀ x+260*num s x+80*H.rootMultiplicity x+
    25*(hasseD (2^k) J B.derivative).rootMultiplicity x:=by
  have bv:B.rootMultiplicity x=H.rootMultiplicity x+num s x:=by
   rw[bo,rootMultiplicity_mul (mul_ne_zero hn (ulM _)),uqa]
  have d:=u6n B x dn
  have o:2^k≤4∨2^k=8∨2^k=16:=by interval_cases k<;>decide
  refine uCWK _ _ _ (B.derivative.rootMultiplicity x) _ (num s₀ x) (num s x) (num tr x)
    (M.rootMultiplicity x) (W.rootMultiplicity x) (2^k) (numle _ x) (numle _ x) (numle _ x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o ?_ ?_ ?_ (both60 x _ _ _ nz)
  ·intro hx;exact hit x (by simpa [num] using hx)
  ·intro hx
   have mem:x∈tr:=by simpa [num] using hx
   have hh:=hit x mem
   have lowB:16≤B.rootMultiplicity x:=by omega
   have lowD:15≤B.derivative.rootMultiplicity x:=by omega
   rw[le_rootMultiplicity_iff jn,eq]
   apply dvd_add
   ·rw[show (16:ℕ)=1+15 by decide,pow_add,pow_one]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr (domain x mem)) ((le_rootMultiplicity_iff dn).mp lowD)
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp lowB) _
  ·have e:=grad x
   unfold num
   split_ifs at *<;>exact e
  ·by_contra odd
   exact (uAcz J x jn (by omega)).1 jd
  ·by_contra odd
   exact (uAcz B.derivative x dn (by omega)).1 (uAP5 B)
  ·intro hx;exact clean x (by simpa [num] using hx)
  ·intro hx;exact other x (by simpa [num] using hx)
  ·intro h₀ h₁
   exact slim x (by simpa [num] using h₀) (by simpa [num] using h₁)
  ·omega
  ·intro hm h0 hp
   by_contra hh
   have dz:B.derivative.eval x=0:=(rootMultiplicity_pos dn).mp (Nat.pos_of_ne_zero hh)
   have z:J.eval x=0:=(rootMultiplicity_pos jn).mp hp
   rw[eq,eval_add,eval_mul,eval_mul,dz,mul_zero,zero_add,eval_C] at z
   have be:B.IsRoot x:=(mul_eq_zero.mp z).resolve_left mn
   have pr:=(rootMultiplicity_pos bn).mpr be
   exact uAQH B x bn (by omega) dz
  ·intro dz
   have v:=uAV1 x J B.derivative jn (uDz8 _ x dn dz) k van
   exact ⟨fun e=>e ▸ v,fun e=>e ▸ v⟩
  ·intro hp he
   have kk:1<k:=by by_contra! h;interval_cases k<;>norm_num at hp
   exact uCc7 jn dn (four x) (van 1 kk) he
  ·intro hd
   let N:=B.rootMultiplicity x
   have un:=mul_ne_zero (C_ne_zero.mpr mn) bn
   have ev:(C μ*B).rootMultiplicity x=N:=by
    rw[rootMultiplicity_mul un,rootMultiplicity_C,zero_add]
   have d0:(X-C x)^(N+1)∣M*B.derivative:=dvd_mul_of_dvd_right
     ((le_rootMultiplicity_iff dn).mp (by unfold N;omega)) _
   have le:N≤J.rootMultiplicity x:=by
    rw[le_rootMultiplicity_iff jn,eq]
    exact dvd_add ((pow_dvd_pow _ (by omega:N≤N+1)).trans d0)
      ((le_rootMultiplicity_iff un).mp ev.ge)
   by_contra ne
   have high:(X-C x)^(N+1)∣J:=(le_rootMultiplicity_iff jn).mp (by unfold N at *;omega)
   rw[eq] at high
   have late:=dvd_sub high d0
   rw[add_sub_cancel_left] at late
   have:= (le_rootMultiplicity_iff un).mpr late
   omega
 have h:=Finset.sum_le_sum pt
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h
 have count (S:Finset F):(∑ x∈roots,num S x)=(roots ∩ S).card:=by
  unfold num
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,smul_eq_mul,mul_one]
 rw[count,count,count,Finset.inter_eq_right.mpr (show tr⊆roots from Finset.subset_union_right),
  ujo J roots Finset.subset_union_left] at h
 have a1:=uj9 a roots
 have a2:=uj9 H roots
 have a3:=uj9 (hasseD (2^k) J B.derivative) roots
 have a4:=Finset.card_le_card (show roots ∩ s₀⊆s₀ from Finset.inter_subset_right)
 have a5:=Finset.card_le_card (show roots ∩ s⊆s from Finset.inter_subset_right)
 omega
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ujy
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
theorem uAXB (a c M W d v:F[X]) (μ:F) (mn:μ≠0) (wn:W≠0)
  (dn:d≠0) (grad:(a*c).derivative=W)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4)):
  ∃ U:F[X],M.derivative=C μ∧C μ*U^4=a^2*(C μ*(a*c)+W*M):=by
 have wd:W.derivative=0:=by rw[←grad];exact uAP5 _
 have de:=congrArg derivative normal
 simp only[derivative_mul,derivative_C,derivative_add,uAD3,ur4,
  zero_mul,mul_zero,zero_add,add_zero,wd,grad] at de
 have md:M.derivative=C μ:=by
  apply mul_left_cancel₀ (mul_ne_zero wn (pow_ne_zero 4 dn))
  linear_combination -de
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[←map_mul,mul_inv_cancel₀ mn,map_one]
 have eq:C μ*(a*v)^4=d^4*(a^2*(C μ*(a*c)+W*M)):=by
  linear_combination -(a^2)*normal- (a^2*W*M*d^4)*CharTwo.two_eq_zero (R:=F[X])
 have dv:d∣a*v:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*(a^2*(C μ*(a*c)+W*M)),?_⟩
  linear_combination C (μ⁻¹)*eq-((a*v)^4)*un
 obtain ⟨U,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨U,md,mul_left_cancel₀ (pow_ne_zero 4 dn) ?_⟩
 linear_combination eq
private theorem uCGS (x y:F[X]):(x+y)^4=x^4+y^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  ← pow_mul,← pow_mul]
theorem uAXD (a c M W P V n m H U:F[X]) (μ:F) (mn:μ≠0)
  (m0:M≠0) (md:M.derivative=C μ)
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
  ∃ A:F[X],M^3*A=n^4*m^2*(a*V+W*U) ∧
   C μ*A^4=(a*n)^4*(H*m).derivative:=by
 let B:=H*m
 let R:=n^4*m^2*(a*V+W*U)
 have jj:=u9K a c M W P V n m H fr grad factor
 change a^2*M^10*(M*B).derivative=_ at jj
 rw[derivative_mul,md] at jj
 rw[fr] at factor
 have eq:C μ*R^4=(M^3)^4*((a*n)^4*B.derivative):=by
  dsimp only[R]
  rw[mul_pow,mul_pow,uCGS,mul_pow,mul_pow]
  dsimp only[B] at jj ⊢
  linear_combination W^4*n^16*m^8*form-a^2*M*n^4*jj+C μ*a^3*n^4*m*factor +
   (C μ*n^4*m*a^4*M^11*H)*CharTwo.two_eq_zero (R:=F[X])
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[←map_mul,mul_inv_cancel₀ mn,map_one]
 have dv:M^3∣R:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*((a*n)^4*B.derivative),?_⟩
  linear_combination C (μ⁻¹)*eq-R^4*un
 obtain ⟨A,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨A,h.symm,mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 3 m0)) ?_⟩
 change (M^3)^4*(C μ*A^4)=(M^3)^4*((a*n)^4*B.derivative)
 linear_combination eq
theorem uAXC (a c M W V n m U A u l:F[X])
  (rel: M^3*A=n^4*m^2*(a*V+W*U)) (grad:(a*c).derivative=W)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0):
  M^2*(M*A).derivative=n^4*m^2*W*(u+U.derivative):=by
 have wd:W.derivative=0:=by rw[←grad];exact uAP5 _
 have eq:M^2*(M*A)=n^4*m^2*(a^2*l+a*c*u+W*U):=by
  rw[vp] at rel
  linear_combination rel
 have de:=congrArg derivative eq
 rw[derivative_mul,ur4,zero_mul,zero_add] at de
 conv_rhs at de =>
  rw[derivative_mul,derivative_mul,ur4,uAD3,zero_mul,mul_zero,
   zero_add,zero_mul,zero_add,derivative_add,derivative_add,derivative_mul,derivative_mul,grad,
   derivative_mul,wd,ud,ld,ur4]
 linear_combination de
end ProximityPrize.SubmissionBinaryLower.umy
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.umy
open Polynomial ujy uqc
open ubQ (uj9 ujo)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private theorem uDL4 (M B A J:F[X]) (μ:F)
  (md:M.derivative=C μ) (je:J=(M*B).derivative):
  C μ*(A*B).derivative=A.derivative*J+(M*A).derivative*B.derivative:=by
 rw[je,derivative_mul,derivative_mul,derivative_mul,md]
 linear_combination -(A.derivative*M*B.derivative)*CharTwo.two_eq_zero (R:=F[X])
private theorem uDL6 (M B A a n m J W r:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:m.rootMultiplicity x≤1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (grad:a^2*M^10*J=W^5*n^12*m^8)
  (cost:ℕ) (good:cost=0∨(cost=40∧16≤B.rootMultiplicity x))
  (en:(A*B).derivative≠0):
  2*a.rootMultiplicity x+J.rootMultiplicity x+cost≤5*(A*B).derivative.rootMultiplicity x:=by
 have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
 have cn:C μ≠0:=C_ne_zero.mpr mn
 have bn:B.derivative≠0:=by
  intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
  rw[Ae,e,mul_zero]
 have val:=congrArg (fun p:F[X]=>p.rootMultiplicity x) grad
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
   uiK _ an,uiK _ M0,uiK _ wn,
   uiK _ nn,uiK _ mm] at val
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) Ae
 rw[rootMultiplicity_mul (mul_ne_zero cn (pow_ne_zero 4 An)),u08 _ mn,
  uiK _ An,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bn),
  uiK _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn)] at ao
 have pay:cost=0∨(cost=40∧15≤J.rootMultiplicity x∧15≤B.derivative.rootMultiplicity x):=by
  rcases good with hz|⟨c,hb⟩
  ·exact .inl hz
  have b0:B≠0:=by intro e;rw[e,rootMultiplicity_zero] at hb;omega
  have q:=u6n (M*B) x (by rwa [←je])
  rw[←je,rootMultiplicity_mul (mul_ne_zero M0 b0)] at q
  have w:=u6n B x bn
  exact .inr ⟨c,by omega,by omega⟩
 let k:=(2*a.rootMultiplicity x+J.rootMultiplicity x+cost+4)/5
 have l:(X-C x)^k∣A.derivative*J:=by
  by_cases dz:A.derivative=0
  ·rw[dz,zero_mul];exact dvd_zero _
  rw[←le_rootMultiplicity_iff (mul_ne_zero dz jn),rootMultiplicity_mul (mul_ne_zero dz jn)]
  have dr:=u6n A x dz
  dsimp only[k]
  rcases pay with zero | pay
  case inr => omega
  by_cases ay:a.rootMultiplicity x=1
  ·by_cases nz:n.rootMultiplicity x=0
   ·have jp:0<J.rootMultiplicity x:=by omega
    omega
   omega
  omega
 have z:(X-C x)^k∣(M*A).derivative*B.derivative:=by
  by_cases dz:(M*A).derivative=0
  ·rw[dz,zero_mul];exact dvd_zero _
  have nz:n^4*m^2*W*r≠0:=by rw[←der];exact mul_ne_zero (pow_ne_zero 2 M0) dz
  have dd:=congrArg (fun p:F[X]=>p.rootMultiplicity x) der
  rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) dz),uiK _ M0,
   rootMultiplicity_mul nz,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn)
     (pow_ne_zero 2 mm)) wn),rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
   uiK _ nn,uiK _ mm] at dd
  rw[←le_rootMultiplicity_iff (mul_ne_zero dz bn),rootMultiplicity_mul (mul_ne_zero dz bn)]
  dsimp only[k]
  omega
 have h:=dvd_add l z
 rw[←uDL4 M B A J μ md je,←le_rootMultiplicity_iff (mul_ne_zero cn en),
  rootMultiplicity_mul (mul_ne_zero cn en),u08 _ mn] at h
 dsimp only[k] at h
 omega
theorem uAlz [IsAlgClosed F] (M B A a n m J W r:F[X]) (μ:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:∀ x,m.rootMultiplicity x≤1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (grad:a^2*M^10*J=W^5*n^12*m^8)
  (tr:Finset F) (hit:∀ y∈tr,16≤B.rootMultiplicity y)
  (sz:B.natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*B.natDegree<4*M.natDegree+160*tr.card):
  M^2*A*J=B*(n^4*m^2*W*r):=by
 have flat:(A*B).derivative=0:=by
  by_contra en
  let s:=a.roots.toFinset ∪ J.roots.toFinset ∪ tr
  have hv (x:F) (_:x∈s):=uDL6 M B A a n m J W r μ x mn md je jn wn M0 an nn mm (simple x) Ae der grad
    (if x∈tr then 40 else 0) (by
     split
     ·exact .inr ⟨rfl,hit x (by assumption)⟩
     ·exact .inl rfl) en
  have cost:=Finset.sum_le_sum hv
  have sum:(∑ x∈s,if x∈tr then (40:ℕ) else 0)=tr.card*40:=by
   rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul]
   have f:s.filter (fun x=>x∈tr)=tr:=by ext;simp[s];tauto
   rw[f]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum,
   ujo a s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ h)),
   ujo J s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_right _ h))] at cost
  have top:=uj9 (A*B).derivative s
  have cn:C μ≠0:=C_ne_zero.mpr mn
  have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
  have bn:B.derivative≠0:=by
   intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
   rw[Ae,e,mul_zero]
  have dc:=congrArg natDegree Ae
  rw[natDegree_C_mul mn,natDegree_pow,natDegree_mul (pow_ne_zero 4 (mul_ne_zero an nn)) bn,
   natDegree_pow,natDegree_mul an nn] at dc
  have db:=natDegree_derivative_le B
  have ep:=(natDegree_derivative_le (A*B)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have jd:J.natDegree=M.natDegree+B.derivative.natDegree:=by
   rw[je,derivative_mul,md,add_comm,natDegree_add_eq_left_of_natDegree_lt,natDegree_mul M0 bn]
   rw[natDegree_C_mul mn,natDegree_mul M0 bn]
   omega
  omega
 rw[←der,je]
 have e:(A*B).derivative=0:=flat
 rw[derivative_mul] at e
 rw[derivative_mul,derivative_mul]
 linear_combination M^3*e-(M^3*B*A.derivative)*CharTwo.two_eq_zero (R:=F[X])
end ProximityPrize.SubmissionBinaryLower.umy
end
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.umy
open Polynomial ujy uqc
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private theorem low60 (p:F[X]) (x:F) (ne:p≠0) (m:ℕ) (lt:m≤p.rootMultiplicity x):
  (X-C x)^m∣p:=(le_rootMultiplicity_iff ne).mp lt
private theorem uDMM (a c W P V u l:F[X]) (x:F)
  (κ:ℕ) (k:1≤κ) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (fr:P=a*V^4+c*W^4) (vp:V=a*l+c*u)
  (cd:κ≤c.rootMultiplicity x) (ld:(X-C x)^κ∣l)
  (ap:2≤a.rootMultiplicity x) (wd:a.rootMultiplicity x+κ-1≤W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):u.eval x≠0:=by
 intro uz
 have up:X-C x∣u:=dvd_iff_isRoot.mpr uz
 have vd:(X-C x)^(κ+1)∣V:=by
  rw[vp]
  apply dvd_add
  ·rw[add_comm,pow_add];exact mul_dvd_mul (low60 a x an 1 (by omega)) ld
  ·rw[pow_succ];exact mul_dvd_mul (low60 c x cn _ cd) up
 let j:=a.rootMultiplicity x+4*κ+1
 have high:(X-C x)^j∣P:=by
  rw[fr]
  apply dvd_add
  ·have v:=(mul_dvd_mul (low60 a x an _ le_rfl) (pow_dvd_pow_of_dvd vd 4))
   rw[←pow_mul,←pow_add] at v
   exact (pow_dvd_pow _ (by unfold j;omega)).trans v
  ·have r:=mul_dvd_mul (low60 c x cn _ cd) (pow_dvd_pow_of_dvd (low60 W x wn _ le_rfl) 4)
   rw[←pow_mul,←pow_add] at r
   exact (pow_dvd_pow _ (by unfold j;omega)).trans r
 rw[←le_rootMultiplicity_iff pn] at high
 dsimp only[j] at high
 omega
private theorem uDMJ (a c W M U:F[X]) (x:F) (μ:F)
  (mn:μ≠0) (cn:c≠0) (wn:W≠0) (M0:M≠0) (an:a≠0)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M))
  (mp:M.rootMultiplicity x=1) (ap:2≤a.rootMultiplicity x)
  (cp:1≤c.rootMultiplicity x) (wp:2≤W.rootMultiplicity x):U.derivative.eval x=0:=by
 by_cases uz:U=0
 ·rw[uz,derivative_zero,eval_zero]
 have dv:(X-C x)^5∣C μ*U^4:=by
  rw[form,show 5=2*2+1 by decide,pow_add,pow_mul]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd (low60 a x an _ ap) 2) (dvd_add ?_ ?_)
  ·exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (low60 c x cn _ cp) _) _
  ·exact dvd_mul_of_dvd_right (low60 M x M0 1 mp.ge) _
 rw[←le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  uiK _ uz,u08 μ mn] at dv
 obtain ⟨b,hb⟩:=low60 U x uz 2 (by omega)
 rw[hb,derivative_mul,ur4,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,
  eval_X,eval_C,sub_self,zero_pow (by decide:2≠0),zero_mul]
theorem uDMD [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y≤1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16≤(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (mp:M.rootMultiplicity x=1) (np:n.rootMultiplicity x=0)
  (bp:H.rootMultiplicity x+m.rootMultiplicity x=1)
  (κ:ℕ) (kt:κ+2*m.rootMultiplicity x=3)
  (cd:κ≤c.rootMultiplicity x) (lp:(X-C x)^κ∣l)
  (wd:a.rootMultiplicity x+κ-1≤W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):
  a.rootMultiplicity x≤1:=by
 by_contra! h
 have sm:=simple x
 obtain ⟨U,md,form⟩:=uAXB a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=uAXD a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=uAXC a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bo:B.rootMultiplicity x=1:=by rw[show B=H*m from rfl,rootMultiplicity_mul b0,bp]
 have bx:B.derivative.eval x≠0:=uAQH B x b0 bo
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[←jg,e,mul_zero])
 have ev:=uAlz M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
 have uv:=uDMM a c W P V u l x κ (by omega) an cn wn pn fr vp cd lp h wd pp
 have Uv:=uDMJ a c W M U x μ mn cn wn M0 an form mp h (by omega) (by omega)
 have rv:(u+U.derivative).eval x≠0:=by rw[eval_add,Uv,add_zero];exact uv
 have rn:u+U.derivative≠0:=fun e=>rv (by rw[e,eval_zero])
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)) wn
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) an0),uiK _ M0,
  rootMultiplicity_mul (mul_ne_zero b0 (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
  uiK _ nn,uiK _ mm,rootMultiplicity_eq_zero rv,mp,np,bo] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 an0)),
  u08 _ mn,uiK _ an0,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd),
  uiK _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn),
  rootMultiplicity_eq_zero bx,np] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  uiK _ an,uiK _ M0,uiK _ wn,
  uiK _ nn,uiK _ mm,np,mp] at jo
 omega
end ProximityPrize.SubmissionBinaryLower.umy
end UnitZSimple60

section UnitZMiss63
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open ujy
variable {F:Type} [Field F] [CharP F 2]

/-- Every simple root of H*m is a locator root. At a putative exterior
simple root the differentiated identity forces A to vanish, hence a also
vanishes. The gradient and the order of its derivative then disagree. -/
theorem uDIP [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y≤1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16≤(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (np:n.eval x≠0) (bp:(H*m).eval x=0) (db:(H*m).derivative.eval x≠0):
  M.eval x=0:=by
 by_contra hx
 obtain ⟨U,md,form⟩:=uAXB a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=uAXD a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=uAXC a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bx:B.derivative.eval x≠0:=db
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=u9K a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[←jg,e,mul_zero])
 have ev:=uAlz M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
 have jx:J.eval x≠0:=by
  unfold J
  rw[derivative_mul,eval_add,eval_mul,show B.eval x=0 from bp,mul_zero,zero_add,eval_mul]
  exact mul_ne_zero hx bx
 have ag:A.eval x=0:=by
  have e:=congrArg (eval x) ev
  simp only [eval_mul,eval_pow,show B.eval x=0 from bp,zero_mul] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right jx)).resolve_left (pow_ne_zero _ hx)
 have ax:a.eval x=0:=by
  have e:=congrArg (eval x) ae
  rw[eval_mul,eval_pow,ag,zero_pow (by decide:4≠0),mul_zero,eval_mul,eval_pow,eval_mul] at e
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_right bx))).resolve_right np
 have pos:0<a.rootMultiplicity x:=(rootMultiplicity_pos an).mpr ax
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  uiK _ an,uiK _ M0,
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  uiK _ wn,uiK _ nn,uiK _ mm,
  rootMultiplicity_eq_zero hx,rootMultiplicity_eq_zero jx] at jo
 have d:=u6n (a*c) x (grad.symm ▸ wn)
 rw[grad,rootMultiplicity_mul (mul_ne_zero an cn)] at d
 omega

theorem uCan {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤424000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (hit:∀ x∈ufV D 3,16≤H.rootMultiplicity x)
  (x:L) (bp:(H*uhp (ufV D 1)).eval x=0)
  (db:(H*uhp (ufV D 1)).derivative.eval x≠0):
  (Ndom.map ι).eval x=0:=by
 by_contra hx
 have none:∀i:I,ι (BinaryIRSProfile.domain i)≠x:=by
  intro j hj
  apply hx
  rw[← hj]
  apply (rootMultiplicity_pos z43_mn).mp
  rw[uup]
  decide
 let i:I:=Classical.arbitrary I
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (D.y i)
 obtain ⟨_,grad,wn,_,_,res⟩:=uoi S mid (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh (D.y i) 2).comp (X^2)).map ι
 let l:=((D.A0sh (D.y i) 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,urI,utz,z43_M]
  have ff:=u5z D hn eq
  omega
 have hits (x:L) (hx:x∈ufV D 3):16≤(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (hit x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,urI,urI,u3S,utz,z43_M]
  have aa:=z43_t D
  have ff:=u5z D hn eq
  omega
 have np:n.eval x≠0:=by
  intro hx'
  have pos:0<n.rootMultiplicity x:=(rootMultiplicity_pos nn).mpr hx'
  unfold n at pos
  rw[uqa,ite_eq_right (u5y none D 0)] at pos
  omega
 apply hx
 exact uDIP a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (hmap_ne d dn) (z43_an D) hCne (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space np bp db
end ProximityPrize.SubmissionBinaryLower.umy
end
end EarlierProof
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open ubQ (uj9 ujo)
def uAQy (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:uARU S η p) {R:Finset L},
   Joint S R → 4*R.card≤512+3*S.U.natDegree ∧ 5*R.card≤1024+3*S.U.natDegree ∧ 6*R.card≤1536+3*S.U.natDegree

theorem uCDL [IsAlgClosed F] (price:uAQy F) (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (jn:J≠0) (mn:M≠0) (nn:μ≠0)
  (h:ℕ) (s R:Finset F)
  (triples exc:Finset F) (sep:Disjoint s exc) (dis:Disjoint (s ∪ exc) triples)
  (outside:Finset F) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4: ∀ x∈outside,4≤B.rootMultiplicity x)
  (bn:B≠0) (derB:D=B.derivative) (hit3: ∀ x∈triples,16≤ B.rootMultiplicity x)
  (bd:B.natDegree≤ s.card+h)
  (small:s.card+h ≤424000)
  (der:D.derivative=0)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8→hasseD (2^i) J D=0)
  (hit: ∀ x∈R,M.eval x=0∧B.eval x=0∧D.eval x≠0)
  (dirty: ∀ x∈s,x∉R→4≤B.rootMultiplicity x)
  (simple:∀ x,B.eval x=0→D.eval x≠0→M.eval x=0)
  (domain:∀ x∈(s ∪ exc) ∪ triples,M.eval x=0)
  (first: ∀ x∈s ∪ exc,x∉R→B.eval x=0∧D.eval x=0):
  R.card=0 ∨
   (s.card+2*exc.card+16*triples.card+2*outside.card≤512+h ∧
    2*s.card+2*exc.card+16*triples.card+2*outside.card≤1024+h ∧
    3*s.card+2*exc.card+16*triples.card+2*outside.card≤1536+h):=by
 by_cases empty:R.card=0
 ·omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
 have dn:D≠0:=by intro n;apply (hit _ hx).2.2;rw[n,eval_zero]
 obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=uCWd η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
 have joint:Joint S R:=by
  intro y hy
  obtain ⟨m,b,d⟩:=hit y hy
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d
  have ge:=(mul_ne_zero_iff.mp d).1
  have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨j0,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez
   exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow]
   have cast:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[cast,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at der
  exact (mul_eq_zero.mp der).resolve_right ep
 have lost (y:F) (hy:y∈(s ∪ exc) \ R):0< g.rootMultiplicity y:=by
  obtain ⟨ins,out⟩:=Finset.mem_sdiff.mp hy
  obtain ⟨b,d⟩:=first y ins out
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply (rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng
  rw[hj,eval_mul,eval_pow] at j
  rw[hd,eval_mul,eval_pow] at d
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
  have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have lost2 (y:F) (hy:y∈(s ∪ exc) \ R):2≤ g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (lost y hy)
  obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr gv
  have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have deep (y:F) (k:ℕ) (hy:k+1≤B.rootMultiplicity y):k≤g.rootMultiplicity y:=by
  have lowD:k≤D.rootMultiplicity y:=by
   rw[derB]
   have d':=u6n B y (by rwa [← derB])
   omega
  have lowJ:k≤J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp lowD) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa [← hd]),ed] at lowD
   omega
  have j0:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa [← hj]),ed] at lowJ
   omega
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have even60 (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact (uAcz g y gn (by omega)).1 gd
 have highloss (y:F) (hy:y∈triples):16≤g.rootMultiplicity y:=by
  have r:=deep y 15 (hit3 y hy)
  have:=even60 y
  omega
 have awayloss (y:F) (hy:y∈outside):4≤g.rootMultiplicity y:=by
  have r:=deep y 3 (hit4 y hy)
  have:=even60 y
  omega
 have plus (y:F) (hy:y∈(s ∪ exc) \ R):
   2+(if y∈s then 2 else 0)≤g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=deep y 3 (dirty y hh (Finset.mem_sdiff.mp hy).2)
   have:=even60 y
   omega
  next=>exact lost2 y hy
 have dis3:Disjoint ((s ∪ exc) \ R) triples:=
  Finset.disjoint_left.mpr fun _ hy ht=> Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hy).1 ht
 let U:=S.U.roots.toFinset
 let T:=U.filter (fun x=> M.eval x=0)
 have uc:U.card=S.U.natDegree:=by
  unfold U
  rw[Multiset.toFinset_card_of_nodup (nodup_roots (umz.sep62 η f)),
   IsAlgClosed.card_roots_eq_natDegree]
 have uz (x:F) (hx:x∈U):S.U.eval x=0:=
  (mem_roots f.un).mp (Multiset.mem_toFinset.mp hx)
 have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
  rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
  linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have ext:Joint S T:=by
  intro x hx
  obtain ⟨mem,me⟩:=Finset.mem_filter.mp hx
  have ue:=uz x mem
  have jx:S.J.eval x=0:=by
   rw[hs,eval_add,eval_mul,me,zero_mul,zero_add,eval_pow] at ue
   exact eq_zero_of_pow_eq_zero ue
  refine ⟨jx,ue,?_⟩
  intro ex
  obtain ⟨a,b,h⟩:=f.red
  have z:=congrArg (eval x) h
  simp only[eval_add,eval_mul,jx,ex,mul_zero,add_zero,eval_one] at z
  exact zero_ne_one z
 have inc:R⊆T:=by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots f.un).mpr (joint x hx).2.1),(hit x hx).1⟩
 have tr:=Finset.card_le_card inc
 have ts:T⊆U:=Finset.filter_subset _ _
 have miss:(U \ T).card=S.U.natDegree-T.card:=by
  rw[Finset.card_sdiff_of_subset ts,uc]
 have us:=Finset.card_le_card ts
 have bz (x:F) (hx:x∈U):B.eval x=0:=by
  apply (mul_eq_zero.mp (show μ*B.eval x=0 from ?_)).resolve_left nn
  have z:=congrArg (eval x) id
  have e:=uz x hx
  rw[hs,eval_add,eval_mul,eval_pow,eval_pow] at e
  rw[hj,hd,eval_mul,eval_pow,eval_add,eval_mul,eval_mul,eval_pow,eval_mul,eval_C] at z
  linear_combination -z+g.eval x*e-(M.eval x*g.eval x*S.e.eval x^(2^8))*CharTwo.two_eq_zero (R:=F)
 have extra (x:F) (hx:x∈U \ T):2≤g.rootMultiplicity x:=by
  obtain ⟨mem,miss⟩:=Finset.mem_sdiff.mp hx
  have ne:M.eval x≠0:=fun e=>miss (Finset.mem_filter.mpr ⟨mem,e⟩)
  have dx:D.eval x=0:=by by_contra bad;exact ne (simple x (bz x mem) bad)
  have jx:J.eval x=0:=by rw[id,eval_add,eval_mul,eval_mul,dx,bz x mem,mul_zero,mul_zero,add_zero]
  have pos:0<g.rootMultiplicity x:=by
   apply (rootMultiplicity_pos gn).mpr
   by_contra neg
   rw[hj,eval_mul,eval_pow] at jx
   rw[hd,eval_mul,eval_pow] at dx
   have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp dx).resolve_left neg)
   have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp jx).resolve_left neg)
   obtain ⟨a,b,r⟩:=f.red
   have z:=congrArg (eval x) r
   simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at z
   exact zero_ne_one z
  have:=even60 x
  omega
 let V:=U \ T
 have dis4:Disjoint (((s ∪ exc) \ R) ∪ triples) (outside ∪ V):=by
  refine Disjoint.mono_left (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) ?_
  apply Finset.disjoint_union_right.mpr
  refine ⟨away,Finset.disjoint_left.mpr ?_⟩
  intro x hx hm
  obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hm
  exact b (Finset.mem_filter.mpr ⟨a,domain x hx⟩)
 have aux (x:F) (hx:x∈outside ∪ V):
   2+(if x∈outside ∩ V then 2 else 0)≤g.rootMultiplicity x:=by
  by_cases a:x∈outside
  ·have:=awayloss x a;split<;>omega
  have:=extra x ((Finset.mem_union.mp hx).resolve_left a)
  simp [a,this]
 have total:=uj9 g ((((s ∪ exc) \ R) ∪ triples) ∪ (outside ∪ V))
 rw[Finset.sum_union dis4,Finset.sum_union dis3] at total
 have inter:=Finset.card_le_card (show R ∩ (s ∪ exc) ⊆ R from Finset.inter_subset_left)
 have more:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum plus) (Finset.sum_le_sum highloss))
    (Finset.sum_le_sum aux)).trans total
 simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter] at more
 have eq1:((s ∪ exc) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 have eq2:(outside ∪ V).filter (fun x=>x∈outside ∩ V)=outside ∩ V:=by ext;simp;tauto
 rw[eq1,eq2,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint sep] at more
 have both:=Finset.card_union_add_card_inter outside V
 change V.card=S.U.natDegree-T.card at miss
 have inter2:=Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
 have inter3:=Finset.card_le_card (show R ∩ s ⊆ s from Finset.inter_subset_right)
 obtain ⟨tiny,low,high⟩:=price f ext
 right
 clear * - more inter inter2 inter3 tr tiny low high dy both miss uc us bd
 omega
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
end UnitZMiss63

section UnitZGlobal60
section
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem uDL5 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤424000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (hit:∀ x∈ufV D 3,16≤H.rootMultiplicity x)
  (i:I)
  (case1:(D.k i=1∧H.rootMultiplicity (ufu i)=0)∨
    (D.k i=2∧H.rootMultiplicity (ufu i)=1)):
  ((D.gj 2).map ι).rootMultiplicity (ufu i)≤1 ∧
    (D.k i=2→((D.gj 2).map ι).rootMultiplicity (ufu i)=0):=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[hnode]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   u8D (D.upQ i 0).1
 have hB:(X-C (ufu i)) ^ (2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
  u8D (D.upQ i 2).1
 have hord:=uABS S mid (D.y i) (ufu i) (2*D.k i) (2*(D.k i-2)) hL hB
 have hC_dvd:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[← map_pow]; ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i) :=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=u9L S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (D.y i)
 obtain ⟨_,grad,wn,_,_,res⟩:=uoi S mid (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh (D.y i) 2).comp (X^2)).map ι
 let l:=((D.A0sh (D.y i) 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=uhp (ufV D 0)
 let m:=uhp (ufV D 1)
 have nn:n≠0:=ulM _
 have mm:m≠0:=ulM _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[uqa];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,uwl,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,uwl,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,urI,utz,z43_M]
  have ff:=u5z D hn eq
  omega
 have hits (x:L) (hx:x∈ufV D 3):16≤(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (hit x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(ufV D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,urI,urI,u3S,utz,z43_M]
  have aa:=z43_t D
  have ff:=u5z D hn eq
  omega
 have r:=uACl D hn eq i
 have nz:n.rootMultiplicity (ufu i)=0:=by
  unfold n
  rw[uxS,ite_eq_right (by omega)]
 have bz:H.rootMultiplicity (ufu i)+m.rootMultiplicity (ufu i)=1:=by
  unfold m;rw[uxS];split<;>omega
 have kt:2*D.k i-1+2*m.rootMultiplicity (ufu i)=3:=by
  unfold m;rw[uxS];split<;>omega
 have pp:(D.ResY.map ι).rootMultiplicity (ufu i)=a.rootMultiplicity (ufu i)+4*(2*D.k i-1):=by
  unfold a;split_ifs at r<;>omega
 have aa:=uDMD a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  (ufu i) m0 (hmap_ne d dn) (z43_an D) hCne (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space hM nz bz _ kt hCge
  ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hL) (by unfold a W;omega) pp
 refine ⟨aa,?_⟩
 intro hk
 unfold a at aa pp
 rw[hk] at hord pp hCge
 omega
end ProximityPrize.SubmissionBinaryLower.umy
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ujy
open Polynomial ucw ucG ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open umy
private theorem bad60 (j k:ℕ) (lo:5≤k) (hi:k<8) (dj:2^k∣j) (cl:uACn 1 j):2^k+64≤j:=by
 obtain ⟨_,w,_,e,g,_⟩:=cl
 interval_cases k<;>norm_num at dj ⊢<;>omega
theorem jet60 [IsAlgClosed F] (price:uAQy F)
  (M a H W:F[X]) (μ:F) (s₀ s:Finset F) (t h:ℕ)
  (mn:M≠0) (hn:H≠0) (nn:μ≠0)
  (lin: ∀ i,M.coeff i≠0 → ∃ k:ℕ,i=2^k)
  (md:M.derivative=C μ)
  (hd:H.natDegree≤ h) (ad:a.natDegree≤ t)
  (η:BF64 →+* F) (R:Finset F) (ex v off:ℕ)
  (dirty:hasseD 2 (M*(H*uhp s)).derivative (H*uhp s).derivative=0 →
    ∀ x∈s,x∉R→4≤(H*uhp s).rootMultiplicity x)
  (split:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (small:s.card+h≤424000)
  (room:60*t+160*s₀.card+290*s.card+110*h<20*M.natDegree+1380*v)
  (exc:Finset F) (eCount:exc.card=ex)
  (two:2*s.card+2*ex+16*v+4*off≤2*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (strong:hasseD 2 (M*(H*uhp s)).derivative (H*uhp s).derivative=0→
   3*s.card+2*ex+16*v+4*off≤3*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (triples:Finset F) (cnt:triples.card=v) (dis:Disjoint s triples)
  (hit3: ∀ x∈triples,16≤ H.rootMultiplicity x)
  (outside:Finset F) (count:outside.card=off) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4:∀ x∈outside,4≤H.rootMultiplicity x)
  (grad:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+(M*(H*uhp s)).derivative.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (four:∀ x,4∣(M*(H*uhp s)).derivative.rootMultiplicity x)
  (ones:∀ x∈s,H.rootMultiplicity x=0→a.rootMultiplicity x=1)
  (slim:∀ x∉s₀,x∉s→H.rootMultiplicity x=1→0<(M*(H*uhp s)).derivative.rootMultiplicity x→a.rootMultiplicity x=0)
  (hit: ∀ x∈R,M.eval x=0∧(H*uhp s).eval x=0∧(H*uhp s).derivative.eval x≠0)
  (sepExc:Disjoint s exc) (sepTriple:Disjoint exc triples)
  (support:∀ x,(H*uhp s).eval x=0→(H*uhp s).derivative.eval x≠0→M.eval x=0)
  (domain:∀ x∈(s ∪ exc) ∪ triples,M.eval x=0)
  (first: ∀ x∈s ∪ exc,x∉R→(H*uhp s).eval x=0∧(H*uhp s).derivative.eval x=0)
  (jn:(M*(H*uhp s)).derivative≠0)
  (one: ∀ x∈s,H.rootMultiplicity x=0 →
   uACn (a.rootMultiplicity x) ((M*(H*uhp s)).derivative.rootMultiplicity x))
  (other: ∀ x ∉ s,H.rootMultiplicity x=0 →
   uACo (a.rootMultiplicity x) ((M*(H*uhp s)).derivative.rootMultiplicity x)):
  2*s.card+2*ex+16*v+4*off≤h ∨ (s.card+2*ex+16*v+2*off≤512+h ∧ 2*s.card+2*ex+16*v+2*off≤1024+h ∧ 3*s.card+2*ex+16*v+2*off≤1536+h)∨93*s.card+32*(2*ex+16*v+4*off)≤35*h:=by
 let clean:=s.filter fun x=> H.rootMultiplicity x=0
 let B:=H*uhp s
 let J:=(M*B).derivative
 have bn:B≠0:=mul_ne_zero hn (ulM s)
 have bd:B.natDegree≤ s.card+h:=by
  unfold B
  rw[natDegree_mul hn (ulM _),urI]
  omega
 have eq:J=M*B.derivative+C μ*B:=by rw[←md,add_comm];exact derivative_mul
 have sd:(C μ*B).natDegree≤ s.card+h:=by
  rw[natDegree_mul (C_ne_zero.mpr nn) bn,natDegree_C,zero_add];exact bd
 have cap (i:ℕ):=uCcw M J B.derivative (C μ*B) i lin eq (s.card+h)
  ((natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)) sd
 have good: ∀ x∈clean,uACn (a.rootMultiplicity x) (J.rootMultiplicity x) ∧
    B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨hs,hx⟩:=Finset.mem_filter.mp hx
  refine ⟨one x hs hx,uAQH B x bn ?_⟩
  rw[rootMultiplicity_mul bn,hx,uqa,ite_eq_left hs]
 have dep:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)
 change 2*s.card+2*ex+16*v+4*off≤2*clean.card+h at two
 by_cases emp:clean.card=0
 ·left;clear * - emp two;omega
 right
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero emp)
 have db:B.derivative≠0:=fun z=> (good x hx).2 (by rw[z,eval_zero])
 have jl:M.natDegree+B.derivative.natDegree≤ J.natDegree:=by
  rw[eq,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_mul mn db];linarith only[sd,deg,small,Nat.zero_le B.derivative.natDegree]),
   natDegree_mul mn db]
 have pay3 (x:F) (hx:x∈triples):16≤ B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit3 x hx).trans (Nat.le_add_right _ _)
 have pay4 (x:F) (hx:x∈outside):4≤B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit4 x hx).trans (Nat.le_add_right _ _)
 by_cases some:∃ k:ℕ,k<8∧hasseD (2^k) J B.derivative≠0
 ·let k:=Nat.find some
  obtain ⟨hi,nz⟩:k<8∧hasseD (2^k) J B.derivative≠0:=Nat.find_spec some
  have van (i:ℕ) (lt:i<k):hasseD (2^i) J B.derivative=0:=by
   by_contra ne
   exact Nat.find_min some lt ⟨by omega,ne⟩
  by_cases low:k<5
  ·have cut:=uDbK a M J B H W μ s₀ s triples hn bn jn db nn eq (uAP5 _) rfl
    grad four hit3 (fun y hy=>domain y (Finset.mem_union_right _ hy)) (fun y hy hh=>(one y hy hh).1) other slim k low nz van
   have d:=cap (2^k)
   clear * - room cut jl d dep ad hd cnt
   omega
  right
  have pay (y:F) (hy:y∈clean):64≤(hasseD (2^k) J B.derivative).rootMultiplicity y:=by
   have dv:=uAV1 y J B.derivative jn (good y hy).2 k van
   have cl:=(good y hy).1
   obtain ⟨m,o⟩:=Finset.mem_filter.mp hy
   rw[ones y m o] at cl
   have c:=bad60 _ k (by omega) hi dv cl
   have r:=uCcv y J B.derivative _ nz
   clear * - c r;omega
  have mass:=(Finset.sum_le_sum pay).trans ((ubQ.uj9 _ clean).trans (cap _))
  rw[Finset.sum_const,smul_eq_mul] at mass
  have gold:=strong (van 1 (by omega))
  change 3*s.card+2*ex+16*v+4*off≤3*clean.card+h at gold
  clear * - gold dep mass
  omega
 push Not at some
 have disAll:Disjoint (s ∪ exc) triples:=Finset.disjoint_union_left.mpr ⟨dis,sepTriple⟩
 have paid:=uCDL price η M B J B.derivative μ split deg jn mn nn h s R triples exc sepExc disAll
  outside away pay4 bn rfl pay3 bd small (uAP5 B) eq some hit (dirty (some 1 (by decide))) support domain first
 rcases paid with none|paid
 ·have nx:x∈R:=by
   by_contra hh
   exact (good x hx).2 (first x (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1) hh).2
  exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,nx⟩)) none)
 left
 rwa [count,eCount,cnt] at paid
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
namespace ProximityPrize.SubmissionBinaryLower.ujy
open umy ucw
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N Ndom)
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ (uj9 ujo)
open ucu (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
noncomputable def uAXG (D:ubN) (H:L[X]):Finset L:=
 let B:=H*uhp (ufV D 1)
 (Finset.univ.map ufu).filter (fun x=> B.eval x=0∧B.derivative.eval x≠0)
theorem uD2A {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0):
  ((∑ i,H.rootMultiplicity (ufu i))+4*outside.card≤ H.natDegree) ∧
  (∀ x∈outside,4≤H.rootMultiplicity x):=by
 let nodes:=Finset.univ.map ufu
 have dis:Disjoint nodes outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,_,hi⟩:=Finset.mem_map.mp h
  exact (common x hx).1 i hi
 have credit (x:L) (hx:x∈outside):4≤ H.rootMultiplicity x:=by
  obtain ⟨away,ax,cx⟩:=common x hx
  have away': ∀ i,ufu i≠x:=away
  have e:=uAnc D hn eq x
  rw[u5P x away,ite_eq_right (u5y away' D 0),
    ite_eq_right (u5y away' D 1),mul_zero,add_zero,add_zero,add_zero] at e
  have u:=u1L S mid R T normal 0 x
  dsimp only at u
  have l:=uABS S mid 0 x 0 0 (by simp) (by simp)
  simp only[mul_zero,add_zero] at l
  have an:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.ucc
  have cn:=(Polynomial.map_ne_zero_iff ι.injective).mpr
   (uoi S mid 0).2.2.2.1
  have ap:=(rootMultiplicity_pos an).mpr (show ((D.gj 2).map ι).IsRoot x from ax)
  have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
   apply (rootMultiplicity_pos cn).mpr
   simpa [Polynomial.IsRoot] using cx
  have w:=u.2.1
  omega
 refine ⟨?_,credit⟩
 have hits:=Finset.sum_le_sum credit
 rw[Finset.sum_const,smul_eq_mul] at hits
 have d:=uj9 H (nodes ∪ outside)
 rw[Finset.sum_union dis] at d
 unfold nodes at d
 rw[Finset.sum_map] at d
 omega
private theorem uAtH {F:Type*} [Field F] [CharP F 2] (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0∧p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[←mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
private theorem uA93 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (ufu i)≠1:=by
 intro small
 have hmap_ne: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hC_dvd:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[← map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have hz:=mul_ne_zero z43_mn hb
 have q:(Ndom.map ι*(H*uhp (ufV D 1))).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hz,hM,rootMultiplicity_mul hb,uxS,hk,small]
  decide
 have j:=(uAtH _ (ufu i) hz (by rw[q])).2
 rw[q] at j
 change (z43J D H).rootMultiplicity (ufu i)+1=3 at j
 have g:=(uzj S mid eq).2 (ufu i)
 simp only[utL,hk,one_ne_zero,↓reduceIte,hM,mul_one,add_zero,z43W] at g
 omega
private theorem uCc6 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:hasseD 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[←pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold hasseD at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),←mul_add] at hz
 have z:hasseD 2 D U=0:=by
  unfold hasseD
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
private theorem uA92 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (hz:hasseD 2 (z43J D H) (H*uhp (ufV D 1)).derivative=0)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (ufu i)≠2:=by
 intro h
 have pm:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have ord:(H*uhp (ufV D 1)).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hb,h,uxS,hk]
  decide
 obtain ⟨dn,t⟩:=uAtH _ (ufu i) hb (by rw[ord])
 obtain ⟨jn,g⟩:=uzj S mid eq
 have u:=g (ufu i)
 have c:=(u1L S mid R T normal (D.y i) (ufu i)).1
 simp only[utL,hk,one_ne_zero,↓reduceIte,pm,mul_one,add_zero,z43W] at u c
 exact uCc6 (x:=ufu i) jn dn (by omega) hz (by omega)
theorem uAt3 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (k:ℕ) (ck:k≤3) (strong:k=3→hasseD 2 (z43J D H) (H*uhp (ufV D 1)).derivative=0)
  (off:ℕ) (d:(∑ i,H.rootMultiplicity (ufu i))+4*off≤ H.natDegree):
  let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map ufu
  k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off ≤
   k*((ufV D 1).filter fun x=> H.rootMultiplicity x=0).card+H.natDegree:=by
 intro exc
 let clean:=(ufV D 1).filter fun x=> H.rootMultiplicity x=0
 let cost (i:I):=(if D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then
   H.rootMultiplicity (ufu i) else 0)+(if 3≤ D.k i then 16 else 0)
 have pt: ∀ i∈(Finset.univ:Finset I),
   k*(if D.k i=1 then 1 else 0)+cost i ≤
   k*(if ufu i∈clean then 1 else 0)+H.rootMultiplicity (ufu i):=by
  intro i _
  have hl:=(uACm S mid cap R T normal i).1
  have hh:=uACl D hn eq i
  by_cases hk:D.k i=1
  ·have nb:cost i=0:=by simp[cost,hk]
   have no:=uA93 S mid cap R T normal hn eq i hk
   have no2 (h3:k=3):=uA92 S mid R T normal hn eq (strong h3) i hk
   simp only[clean,Finset.mem_filter,utL,hk,true_and,nb,↓reduceIte]
   split_ifs<;>simp only[mul_one,mul_zero]<;>omega
  ·rw[ite_eq_right hk,mul_zero]
   unfold cost u1M at *
   split_ifs at hl ⊢<;>omega
 have hb: ∑ i,cost i=(∑ x∈exc,H.rootMultiplicity x)+16*D.n3:=by
  unfold cost exc ubN.n3
  rw[Finset.sum_add_distrib,Finset.sum_map,← Finset.sum_filter,← Finset.sum_filter,
   Finset.sum_const,smul_eq_mul]
  ring
 have h:=Finset.sum_le_sum pt
 rw[Finset.sum_add_distrib,hb,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
 have hc: ∑ i,(if ufu i∈clean then (1:ℕ) else 0)≤ clean.card:=by
  have f: ∑ x∈Finset.univ.map ufu,(if x∈clean then (1:ℕ) else 0)≤ clean.card:=by
   rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
   exact Finset.card_le_card fun _ h=> (Finset.mem_filter.mp h).2
  simpa only [Finset.sum_map] using f
 have c1: ∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold ubN.n1
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off≤k*clean.card+_
 rw[c1] at h
 have cut:=Nat.mul_le_mul_left k hc
 omega
end
section
theorem uAXS:Ndom.map ι =
  linear (ι.comp (algebraMap BF64 K)) low6+(linear (ι.comp (algebraMap BF64 K)) high6)^(2^8):=by
 have map (xs:List BF64):(linear (algebraMap BF64 K) xs).map ι =
    linear (ι.comp (algebraMap BF64 K)) xs:=by
  have e:(mapRingHom ι).comp (C.comp (algebraMap BF64 K)) =
    C.comp (ι.comp (algebraMap BF64 K)):=by ext;simp
  unfold linear
  have h:=leval_map (C.comp (algebraMap BF64 K)) (mapRingHom ι) xs (Polynomial.X:K[X])
  rw[e] at h
  simpa using h
 rw[split6,Polynomial.map_add,Polynomial.map_pow,map,map]
theorem uD19 (price:uAQy L) {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤ h+2097176)
  (low:D.n1+h≤424000)
  (ad:((D.gj 2).map ι).natDegree≤D.n0+D.n1+h)
  (room:110*D.n0+175*D.n1+85*h<20971520+690*D.n3)
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3):
  2*D.n1+2*nativeExceptional D+16*D.n3+4*outside.card≤h ∨ (D.n1+2*nativeExceptional D+16*D.n3+2*outside.card≤512+h ∧ 2*D.n1+2*nativeExceptional D+16*D.n3+2*outside.card≤1024+h ∧ 3*D.n1+2*nativeExceptional D+16*D.n3+2*outside.card≤1536+h) ∨
   93*D.n1+32*(2*nativeExceptional D+16*D.n3+4*outside.card)≤35*h:=by
 obtain ⟨H,hn,eq⟩:=uBQT S mid cap R T normal
 have deg:H.natDegree≤ h:=by
  have d:=u5z D hn eq
  omega
 obtain ⟨loss,pay4⟩:=uD2A S mid R T normal hn eq outside common
 have jn:=(uzj S mid eq).1
 obtain ⟨md,nn,_⟩:=ucP.ue4
 have nn':ι (Ndom.coeff 1)≠0:=fun z=> nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(Ndom.map ι).derivative=C (ι (Ndom.coeff 1)):=by
  rw[derivative_map,md,Polynomial.map_C]
 let B:=H*uhp (ufV D 1)
 have bn:B≠0:=mul_ne_zero hn (ulM _)
 have hit: ∀ x∈uAXG D H,
   (Ndom.map ι).eval x=0∧B.eval x=0∧B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨mem,h⟩:=Finset.mem_filter.mp hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  refine ⟨?_,h⟩
  exact (rootMultiplicity_pos z43_mn).mp (by change 0<(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i));rw[uup i];decide)
 have doubled:=uAt3 S mid cap R T normal hn eq 2 (by decide) (by omega) outside.card loss
 have triples:(ufV D 3).card=D.n3:=by
  rw[ufV,Finset.card_map]
  unfold ubN.n3
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have:=cap i
  omega
 have sep:Disjoint (ufV D 1) (ufV D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have:=(utL D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2
  omega
 have ht (x:L) (hx:x∈ufV D 3):16≤ H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have h3:=(Finset.mem_filter.mp hi).2
  have hl:=(uACm S mid cap R T normal i).1
  have hh:=uACl D hn eq i
  simp[u1M,h3] at hl hh
  omega
 let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map ufu
 have count:exc.card=nativeExceptional D:=Finset.card_map _
 have hx (x:L) (hx:x∈exc):0<((D.gj 2).map ι).rootMultiplicity x ∧
   0<H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have mem:=(Finset.mem_filter.mp hi).2
  constructor
  ·apply (rootMultiplicity_pos (z43_an D)).mpr
   change ((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,uAnh D mid i mem.2,map_zero]
  ·have hl:=(uACm S mid cap R T normal i).1
   have hh:=uACl D hn eq i
   have hb:1≤ u1M D i:=by rw[u1M,ite_eq_left mem];omega
   omega
 have sepExc:Disjoint (ufV D 1) exc:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h1 h2
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h1':=(utL D 1 i).mp h1
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have weighted:2*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*outside.card≤
   2*((ufV D 1).filter fun x=>H.rootMultiplicity x=0).card+h:=
  doubled.trans (Nat.add_le_add_left deg _)
 have sepTriple:Disjoint exc (ufV D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h2 h3
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h3':=(utL D 3 i).mp h3
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have first: ∀ x∈ufV D 1 ∪ exc,x∉uAXG D H→B.eval x=0∧B.derivative.eval x=0:=by
  intro x hy miss
  have mem:x∈Finset.univ.map ufu:=by
   rcases Finset.mem_union.mp hy with h1|h2
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h1
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have xr:B.eval x=0:=by
   apply (rootMultiplicity_pos bn).mp
   unfold B
   rw[rootMultiplicity_mul bn,uqa]
   rcases Finset.mem_union.mp hy with h1|h2
   ·rw[ite_eq_left h1]; omega
   ·exact (hx x h2).2.trans_le (Nat.le_add_right _ _)
  refine ⟨xr,?_⟩
  by_contra n
  exact miss (Finset.mem_filter.mpr ⟨mem,xr,n⟩)
 have dirty (hz:hasseD 2 (z43J D H) B.derivative=0) (x:L)
   (hx:x∈ufV D 1) (miss:x∉uAXG D H):4≤B.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hk:=(Finset.mem_filter.mp hi).2
  have no:=uA93 S mid cap R T normal hn eq i hk
  have no2:=uA92 S mid R T normal hn eq hz i hk
  have zero:=(first _ (Finset.mem_union_left _ ((utL D 1 i).mpr hk)) miss).2
  have small:B.rootMultiplicity (ufu i)≠1:=fun h=>uAQH B _ bn h zero
  unfold B at small ⊢
  rw[rootMultiplicity_mul bn,uxS,hk] at small ⊢
  simp only[↓reduceIte] at small ⊢
  omega
 have top:=uDL5 S mid R T normal hn eq h upper low space triples ht
 have payExc:2*nativeExceptional D≤∑ x∈exc,H.rootMultiplicity x:=by
  have pt (x:L) (hh:x∈exc):2≤H.rootMultiplicity x:=by
   obtain ⟨a,b⟩:=hx x hh
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hh
   have ki:=(Finset.mem_filter.mp hi).2.1
   by_contra! small
   have z:=(top i (.inr ⟨ki,by omega⟩)).2 ki
   exact (Nat.ne_of_gt a) z
  simpa only [Finset.sum_const,smul_eq_mul,count,mul_comm] using Finset.sum_le_sum pt
 have ones (x:L) (h1:x∈ufV D 1) (hz:H.rootMultiplicity x=0):
   ((D.gj 2).map ι).rootMultiplicity x=1:=by
  have hp:=(uBQU S mid cap R T normal hn eq x h1 hz).1
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h1
  have ki:=(Finset.mem_filter.mp hi).2
  exact Nat.le_antisymm (top i (.inl ⟨ki,hz⟩)).1 hp
 have slim (x:L) (h0:x∉ufV D 0) (h1:x∉ufV D 1)
   (hh:H.rootMultiplicity x=1) (hj:0<(z43J D H).rootMultiplicity x):
   ((D.gj 2).map ι).rootMultiplicity x=0:=by
  have o:B.rootMultiplicity x=1:=by
   unfold B;rw[rootMultiplicity_mul bn,uqa,ite_eq_right h1,add_zero,hh]
  have z:(z43J D H).eval x=0:=(rootMultiplicity_pos jn).mp hj
  have bz:B.eval x=0:=(rootMultiplicity_pos bn).mp (by rw[o];decide)
  change (Ndom.map ι*B).derivative.eval x=0 at z
  rw[derivative_mul,eval_add,eval_mul,bz,mul_zero,zero_add,eval_mul] at z
  have nz:=(mul_eq_zero.mp z).resolve_right (uAQH B x bn o)
  have pos:=(rootMultiplicity_pos z43_mn).mpr nz
  obtain ⟨i,rfl⟩:∃i,ufu i=x:=by
   by_contra! none
   have m:=u5P x none
   exact (Nat.ne_of_gt pos) m
  have k0:D.k i≠0:=fun v=>h0 ((utL D 0 i).mpr v)
  have k1:D.k i≠1:=fun v=>h1 ((utL D 1 i).mpr v)
  have k3:D.k i≠3:=by
   intro v
   have c:=ht _ ((utL D 3 i).mpr v)
   clear * - c hh;omega
  have k2:D.k i=2:=by have u:=cap i;clear * - k0 k1 k3 u;omega
  exact (top i (.inr ⟨k2,hh⟩)).2 k2
 have away:Disjoint ((ufV D 1 ∪ exc) ∪ ufV D 3) outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x mem out
  have none:=(common x out).1
  rcases Finset.mem_union.mp mem with mem|mem
  ·rcases Finset.mem_union.mp mem with mem|mem
   ·exact u5y none D 1 mem
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp mem
   exact none i e
  exact u5y none D 3 mem
 have domain:∀ x∈(ufV D 1 ∪ exc) ∪ ufV D 3,(Ndom.map ι).eval x=0:=by
  intro x hx
  have mem:x∈Finset.univ.map ufu:=by
   rcases Finset.mem_union.mp hx with h|h
   ·rcases Finset.mem_union.mp h with h|h
    ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
     exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
   exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  apply (rootMultiplicity_pos z43_mn).mp
  change 0<(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))
  rw[uup]
  decide
 have bd:=jet60 price (Ndom.map ι) ((D.gj 2).map ι) H (z43W D) (ι (Ndom.coeff 1))
  (ufV D 0) (ufV D 1) (D.n0+D.n1+h) h z43_mn hn nn' uBQW md' deg ad
  _ (uAXG D H) (nativeExceptional D) D.n3 outside.card dirty uAXS z43_M
  (by rw[utz];exact low) (by rw[u3S,utz,z43_M];clear * - room;omega)
  exc count (by rw[utz];clear * - payExc weighted;omega) (by
   intro hz
   rw[utz]
   have r:=(uAt3 S mid cap R T normal hn eq 3 (by decide) (fun _=>hz) outside.card loss).trans
    (Nat.add_le_add_left deg _)
   unfold exc at payExc;clear * - payExc r;omega)
  (ufV D 3) triples sep ht outside rfl away pay4 (uzj S mid eq).2 (by
   intro x
   have g:=(uzj S mid eq).2 x
   have c:=(u1L S mid R T normal 0 x).1
   simp only[z43W,z43J] at g
   clear * - g c
   split_ifs at g <;> omega) ones slim
  hit sepExc sepTriple (uCan S mid R T normal hn eq h upper low space triples ht) domain first jn (uBQU S mid cap R T normal hn eq) (uD17 S mid R T normal hn eq)
 simp only[utz] at bd
 exact bd
end
end ProximityPrize.SubmissionBinaryLower.ujy
end
end UnitZGlobal60
end
end
