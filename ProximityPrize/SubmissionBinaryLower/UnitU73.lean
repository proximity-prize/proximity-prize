import ProximityPrize.SubmissionBinaryLower.ShortU73
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def uz1(η:BF64 →+* F):Prop:=∀ (U:F[X])(x y:F),
 linear η aou=U+C x*U^32+C y*U^64->U.natDegree<65536->False
variable [PerfectRing F 2]
theorem dHx(a b:F[X]):(a+b)^32=a^32+b^32:=add_pow_char_pow a b 2 5
private theorem eB6{d f g t h y l:F[X]}
 (low:h=d*t^2+f*t+g)(high:t=y+(d^32*l^2+f^32*l+g^32)):
 y+h^32=t+f^32*(l+t^32)+d^32*(l+t^32)^2:=by
 rw[low,dHx,dHx,mul_pow,mul_pow,CharTwo.add_sq]
 linear_combination (norm:=(ring_nf;try simp [CharTwo.two_eq_zero])) -high
private theorem drw(η:BF64 →+* F):
 linear η aou=linear η anF+(linear η aFZ)^32:=by
 have j:aou=plus anF (Fq.shift 5 aFZ):=by decide+kernel
 unfold linear;rw[j,afO,avk];rfl
theorem lrh(η:BF64 →+* F)(small:uz1 η)
 {d f g t:F[X]}(dt:t.natDegree=1024)
 (dd:d.natDegree=0)(df:f.natDegree<=31)(dg:g.natDegree<=32)
 (low:linear η aph=d*t^2+f*t+g)
 (high:t=linear η akR+(d^32*(linear η anF)^2+f^32*linear η anF+g^32)):False:=by
 obtain⟨r,nr,dr⟩:=u1v η
 have f0:=mma dt (by rw[u0G,natDegree_C]) (by rw[u0G,natDegree_C])
    (by rw[dr];exact C_ne_zero.mpr nr) (by rw[dr,natDegree_C]) dd df dg low high
 obtain⟨u,ue⟩:=natDegree_eq_zero.mp dd
 obtain⟨v,ve⟩:=natDegree_eq_zero.mp f0
 let l:=linear η anF
 let U:=l+t^32
 apply small U ((v^32)^32) ((u^32)^32)
 ·rw[drw,bdT,eB6 low high,<-ue,<-ve]
  change l+(t+(C v)^32*U+(C u)^32*U^2)^32=_
  rw[dHx,dHx,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow]
  change _=l+t^32+_+_
  ring
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have dl:l.natDegree=16:=(unt η).dl
 rw[natDegree_pow,dl];omega
private theorem bSx{c:F[X]}(cn:c≠0)(cz:c.natDegree=0)(u:F[X]):
 ∃v:F[X],u=c*v/\u.natDegree=v.natDegree:=by
 obtain⟨x,hx⟩:=natDegree_eq_zero.mp cz
 have nx:x≠0:=by intro z;apply cn;rw[<-hx,z,map_zero]
 exact⟨C x⁻¹*u,by rw[<-hx,<-mul_assoc,<-map_mul,mul_inv_cancel₀ nx,map_one,one_mul],
    (natDegree_C_mul (inv_ne_zero nx)).symm⟩
theorem jea(η:BF64 →+* F)(small:uz1 η){c d f g p e:F[X]}
 (cn:c≠0)(en:e≠0)(cz:c.natDegree=0)(ez:e.natDegree=0)
 (hp:p.natDegree=1024)(dd:d.natDegree=0)(df:f.natDegree<=31)(dg:g.natDegree<=32)
 (low:c*e^2*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*c^32=e*(linear η akR*c^32+(d^32*(linear η anF)^2+f^32*linear η anF+g^32))):False:=by
 obtain⟨t,tp,td⟩:=bSx en ez p
 obtain⟨D,du,Dd⟩:=bSx cn cz d
 obtain⟨B,bu,Bd⟩:=bSx cn cz f
 obtain⟨G,gu,Gd⟩:=bSx cn cz g
 apply lrh (d:=D) (f:=B) (g:=G) (t:=t) η small (by omega)
    (by omega) (by omega) (by omega)
 ·apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  rw[du,bu,gu,tp] at low
  rw[<-CharTwo.neg_eq (D*t^2+B*t+G)]
  linear_combination low
 apply mul_left_cancel₀ (mul_ne_zero en (pow_ne_zero 32 cn))
 rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at high
 linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
section UnitMap67
section EarlierProof
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem unU{m:ℕ}{a:F[X]}{x:F}(u:a.eval x=0)(d:a.natDegree<=m):
 ∃r:F[X],a=(Polynomial.X-C x)*r/\r.natDegree<=m-1/\(a≠0->0<m):=by
 obtain⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine⟨r,e,?_⟩
 by_cases zr:r=0
 ·simp [zr] at e
  simp [zr,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) zr,natDegree_X_sub_C] at d
 exact⟨by omega,fun _=>by omega⟩
def Balanced81 : Prop :=
 ∀{F:Type} [Field F] [CharP F 2] [IsAlgClosed F] [PerfectRing F 2]
 (η:BF64 →+* F) {e p a b c d f g:F[X]}
 (cp:IsCoprime e p)(en:e≠0)(top:808<=max p.natDegree e.natDegree)
 (dp:p.natDegree<=1247)(de:e.natDegree<=1202)
 (gN1:600<e.natDegree)(close:p.natDegree<e.natDegree+54)
 (da:a.natDegree<=200)(db:b.natDegree<=200)(dc:c.natDegree<=200)
 (dd:d.natDegree<=200)(df:f.natDegree<=200)(dg:g.natDegree<=200)
 (nz:a≠0\/b≠0)(sep:b≠0\/f≠0)(prim:bil a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32))),False
theorem fu1[IsAlgClosed F] [PerfectRing F 2](η:BF64 →+* F)(small:uz1 η)
 {e p a b c d f g:F[X]}{m:ℕ}
 (cp:IsCoprime e p)(en:e≠0)(top:808<=max p.natDegree e.natDegree)
 (dp:p.natDegree<=1247)(de:e.natDegree<=1202)
 (safe:(e.natDegree<=600\/e.natDegree+54<=p.natDegree)\/Balanced81∧(b≠0∨f≠0))(dm:m<=200)
 (da:a.natDegree<=m)(db:b.natDegree<=m)(dc:c.natDegree<=m)
 (dd:d.natDegree<=m)(df:f.natDegree<=m)(dg:g.natDegree<=m)
 (nz:a≠0\/b≠0\/(c≠0/\e.natDegree<=500))
 (low:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32))):False:=by
 induction m using Nat.strong_induction_on generalizing a b c d f g with
 | ind m ih=>
  by_cases prim:bil a b c d f g
  ·have dl:∀x:F,(derivative (linear η anF)).eval x≠0:=by
    obtain⟨r,nr,eq⟩:=u1v η
    intro x;rw[eq,eval_C];exact nr
   by_cases sb:e.natDegree<=600
   ·obtain⟨za,zb,cz,ez,hp,dd',df',dg'⟩:=fwc (unt η) (bHJ η) dl
      cp en (by omega) dp sb (db.trans dm) (dc.trans dm) (dd.trans dm) (df.trans dm)
      (dg.trans dm) (nz.imp_right (fun h=>h.imp_right And.left)) prim low high
    obtain⟨cn,es⟩:c≠0/\e.natDegree<=500:=by simpa only[za,zb,ne_eq,not_true_eq_false,false_or] using nz
    apply jea η small cn en cz ez hp dd' df' dg'
    ·simpa only[za,zb,zero_mul,zero_add] using low
    simpa only[za,zb,zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] using high
   ·by_cases gg:e.natDegree+54<=p.natDegree
    ·exact ilF (unt η) (bHJ η) dl cp en (by omega) dp (by omega) de gg
      (da.trans dm) (db.trans dm) (dc.trans dm) (dd.trans dm) (df.trans dm) (dg.trans dm)
      (nz.imp_right (fun h=>h.imp_right And.left)) prim low high
    have w:=safe.resolve_left (by omega)
    exact w.1 η cp en top dp de (by omega) (by omega)
      (da.trans dm) (db.trans dm) (dc.trans dm) (dd.trans dm) (df.trans dm) (dg.trans dm)
      (nz.imp_right (fun h=>h.resolve_right (by omega))) w.2 prim low high
  unfold bil at prim
  push Not at prim
  obtain⟨x,za,zb,zc,zd,zf,zg,_⟩:=prim
  obtain⟨A,ea,ua,ha⟩:=unU za da
  obtain⟨B,eb,ub,hb⟩:=unU zb db
  obtain⟨C₀,ec,uc,hc⟩:=unU zc dc
  obtain⟨D,ed,ud,_⟩:=unU zd dd
  obtain⟨V,ef,uf,_⟩:=unU zf df
  obtain⟨G,eg,ug,_⟩:=unU zg dg
  have pos:0<m:=nz.elim ha (fun h=>h.elim hb (fun t=>hc t.1))
  have ss:(e.natDegree<=600\/e.natDegree+54<=p.natDegree)\/Balanced81∧(B≠0∨V≠0):=by
   rw[eb,ef] at safe
   exact safe.imp_right (fun h=>⟨h.1,h.2.imp right_ne_zero_of_mul right_ne_zero_of_mul⟩)
  apply ih (m-1) (by omega) ss (by omega) ua ub uc ud uf ug
  ·rw[ea,eb,ec] at nz
   exact nz.imp right_ne_zero_of_mul (fun h=>h.imp right_ne_zero_of_mul (fun t=>⟨right_ne_zero_of_mul t.1,t.2⟩))
  ·apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ec,ed,ef,eg] at low
   linear_combination low
  apply mul_left_cancel₀ (pow_ne_zero 32 (X_sub_C_ne_zero x))
  rw[ea,eb,ec,ed,ef,eg] at high
  simp only[mul_pow] at high
  linear_combination high
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
end EarlierProof
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem fvn(η:BF64 →+* F)(small:uz1 ((algebraMap F (AlgebraicClosure F)).comp η))
 {e p a b c d f g:F[X]}
 (cp:IsCoprime e p)(en:e≠0)(top:808<=max p.natDegree e.natDegree)
 (dp:p.natDegree<=1247)(de:e.natDegree<=1202)
 (safe:(e.natDegree<=600\/e.natDegree+54<=p.natDegree)\/Balanced81∧(b≠0∨f≠0))
 (da:a.natDegree<=200)(db:b.natDegree<=200)(dc:c.natDegree<=200)
 (dd:d.natDegree<=200)(df:f.natDegree<=200)(dg:g.natDegree<=200)
 (nz:a≠0\/b≠0\/(c≠0/\e.natDegree<=500))
 (low:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)=
  e*(linear η akR*(a^32*(linear η anF)^2+b^32*linear η anF+c^32)+
  (d^32*(linear η anF)^2+f^32*linear η anF+g^32))):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have nn {a:F[X]}(n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have hd (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have hl (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[bsz]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[cm];simp[φ]
 apply fu1 (m:=200) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (f:=φ f) (g:=φ g)
   (σ.comp η) small (cp.map φ) (nn en) (by rwa[hd,hd]) (by rwa[hd]) (by rwa[hd]) (by rw[hd,hd];exact safe.imp_right (fun h=>⟨h.1,h.2.imp nn nn⟩))
   le_rfl (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd])
 ·rw[hd]
  exact nz.imp nn (fun h=>h.imp nn (fun t=>⟨nn t.1,t.2⟩))
 ·simpa only[map_add,map_mul,map_pow,map_zero,hl] using congrArg φ low
 simpa only[map_add,map_mul,map_pow,hl] using congrArg φ high
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
end UnitMap67
