import ProximityPrize.SubmissionBinaryLower.ShortU73
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def uz1 (η:BF64 →+* F):Prop:=∀ (U:F[X]) (x y:F),
  linear η row21=U+C x*U^32+C y*U^64 -> U.natDegree<65536 -> False
variable [PerfectRing F 2]
lemma plus32 (a b:F[X]):(a+b)^32=a^32+b^32:=add_pow_char_pow a b 2 5
private lemma join67 {d f g t h y l:F[X]}(b:h=d*t^2+f*t+g)(a:t=y+(d^32*l^2+f^32*l+g^32)):
 y+h^32=t+f^32*(l+t^32)+d^32*(l+t^32)^2:=by rw[b,plus32,plus32,mul_pow,mul_pow,CharTwo.add_sq];linear_combination (norm:=(ring_nf;try simp[CharTwo.two_eq_zero])) -a
private lemma uAPg (η:BF64 →+* F):
 linear η row21=linear η low3+(linear η high3)^32:=by
 have j:row21=plus low3 (ucw.shift 5 high3):=by decide +kernel
 unfold linear;rw[j,lplus,lshift];rfl
lemma uBgp (η:BF64 →+* F)(e:uz1 η)
 {d f g t:F[X]}(dt:t.natDegree=1024)(c:d.natDegree=0)(h:f.natDegree<=31)(i:g.natDegree<=32)(b:linear η rowH=d*t^2+f*t+g)(a:t=linear η rowY+(d^32*(linear η low3)^2+f^32*linear η low3+g^32)):False:=by
 obtain ⟨r,nr,dr⟩:=u1v η
 have j:=uDKZ dt (by rw[u0G,natDegree_C]) (by rw[u0G,natDegree_C])
    (by rw[dr];exact C_ne_zero.mpr nr) (by rw[dr,natDegree_C]) c h i b a
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp c;obtain ⟨v,ve⟩:=natDegree_eq_zero.mp j;let l:=linear η low3;let U:=l+t^32;apply e U ((v^32)^32) ((u^32)^32)
 .rw[uAPg,high67,join67 b a,<-ue,<-ve]
  change l+(t+(C v)^32*U+(C u)^32*U^2)^32=_;rw[plus32,plus32,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow];change _=l+t^32+_+_;ring
 apply lt_of_le_of_lt (natDegree_add_le _ _);have dl:l.natDegree=16:=(unt η).dl;rw[natDegree_pow,dl];omega
private lemma quo67 {c:F[X]}(b:c≠0)(d:c.natDegree=0)(u:F[X]):
 ∃v:F[X],u=c*v /\ u.natDegree=v.natDegree:=by
 obtain ⟨x,hx⟩:=natDegree_eq_zero.mp d;have a:x≠0:=by intro z;apply b;rw[<-hx,z,map_zero]
 exact ⟨C x⁻¹*u,by rw[<-hx,<-mul_assoc,<-map_mul,mul_inv_cancel₀ a,map_one,one_mul],
    (natDegree_C_mul (inv_ne_zero a)).symm⟩
lemma unit73 (η:BF64 →+* F)(k:uz1 η) {c d f g p e:F[X]}(a:c≠0)(h:e≠0)(b:c.natDegree=0)(l:e.natDegree=0)(q:p.natDegree=1024)(m:d.natDegree=0)(n:f.natDegree<=31)(o:g.natDegree<=32)(j:c*e^2*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)(i:p*c^32=e*(linear η rowY*c^32+(d^32*(linear η low3)^2+f^32*linear η low3+g^32))):False:=by
 obtain ⟨t,tp,td⟩:=quo67 h l p;obtain ⟨D,du,Dd⟩:=quo67 a b d;obtain ⟨B,bu,Bd⟩:=quo67 a b f;obtain ⟨G,gu,Gd⟩:=quo67 a b g
 apply uBgp (d:=D) (f:=B) (g:=G) (t:=t) η k (by omega)
    (by omega) (by omega) (by omega)
 .apply mul_left_cancel₀ (mul_ne_zero a (pow_ne_zero 2 h))
  rw[du,bu,gu,tp] at j;rw[<-CharTwo.neg_eq (D*t^2+B*t+G)];linear_combination j
 apply mul_left_cancel₀ (mul_ne_zero h (pow_ne_zero 32 a));rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at i;linear_combination i
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
section UnitMap67
section EarlierProof
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma unU {m:ℕ} {a:F[X]} {x:F}(u:a.eval x=0)(d:a.natDegree<=m):
 ∃r:F[X],a=(Polynomial.X-C x)*r /\ r.natDegree<=m-1 /\ (a≠0->0<m):=by obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u);refine ⟨r,e,?_⟩;by_cases b:r=0;{simp[b] at e;simp[b,e]};rw[e,natDegree_mul (X_sub_C_ne_zero x) b,natDegree_X_sub_C] at d;exact ⟨by omega,fun _=>by omega⟩
lemma uAkh [IsAlgClosed F] [PerfectRing F 2](η:BF64 →+* F)(aa:uz1 η)
 {e p a b c d f g:F[X]} {m:ℕ}(w:IsCoprime e p)(v:e≠0)(top:768<=max p.natDegree e.natDegree)(dp:p.natDegree<=1202)(de:e.natDegree<=1202)(ab:e.natDegree<=560\/e.natDegree+54<=p.natDegree)(i:m<=200)(y:a.natDegree<=m)(db:b.natDegree<=m)(n:c.natDegree<=m)(o:d.natDegree<=m)(q:f.natDegree<=m)(s:g.natDegree<=m)(k:a≠0\/b≠0\/(c≠0/\e.natDegree<=500))(l:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)(j:p*(a^32*(linear η low3)^2+b^32*linear η low3+c^32)=
  e*(linear η rowY*(a^32*(linear η low3)^2+b^32*linear η low3+c^32)+
  (d^32*(linear η low3)^2+f^32*linear η low3+g^32))):False:=by
 induction m using Nat.strong_induction_on generalizing a b c d f g with
 | ind m ih=>
  by_cases prim:Prim67 a b c d f g
  .have z:∀x:F,(derivative (linear η low3)).eval x≠0:=by
    obtain ⟨r,nr,eq⟩:=u1v η;intro x;rw[eq,eval_C];exact nr
   by_cases sb:e.natDegree<=560
   .obtain ⟨za,zb,cz,ez,hp,dd',df',dg'⟩:=uAmV (unt η) (degH67 η) z
      w v (by omega) dp sb (db.trans i) (n.trans i) (o.trans i) (q.trans i)
      (s.trans i) (k.imp_right (fun h=> h.imp_right And.left)) prim l j
    obtain ⟨cn,es⟩:c≠0/\e.natDegree<=500:=by simpa only[za,zb,ne_eq,not_true_eq_false,false_or] using k
    apply unit73 η aa cn v cz ez hp dd' df' dg'
    .simpa only[za,zb,zero_mul,zero_add] using l
    simpa only[za,zb,zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] using j
   .have gg:=ab.resolve_left sb
    exact largeDenConic (unt η) (degH67 η) z w v (by omega) dp (by omega) de gg
      (y.trans i) (db.trans i) (n.trans i) (o.trans i) (q.trans i) (s.trans i)
      (k.imp_right (fun h=>h.imp_right And.left)) prim l j
  unfold Prim67 at prim
  push Not at prim
  obtain ⟨x,za,zb,zc,zd,zf,zg,_⟩:=prim;obtain ⟨A,ea,ua,ha⟩:=unU za y;obtain ⟨B,eb,ub,hb⟩:=unU zb db;obtain ⟨C₀,ec,uc,hc⟩:=unU zc n;obtain ⟨D,ed,ud,_⟩:=unU zd o;obtain ⟨V,ef,uf,_⟩:=unU zf q;obtain ⟨G,eg,ug,_⟩:=unU zg s;have ac:0<m:=k.elim ha (fun h=>h.elim hb (fun t=>hc t.1))
  apply ih (m-1) (by omega) (by omega) ua ub uc ud uf ug
  .rw[ea,eb,ec] at k
   exact k.imp right_ne_zero_of_mul (fun h=>h.imp right_ne_zero_of_mul (fun t=>⟨right_ne_zero_of_mul t.1,t.2⟩))
  .apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ec,ed,ef,eg] at l;linear_combination l
  apply mul_left_cancel₀ (pow_ne_zero 32 (X_sub_C_ne_zero x));rw[ea,eb,ec,ed,ef,eg] at j;simp only[mul_pow] at j;linear_combination j
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end EarlierProof
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma uAlB (η:BF64 →+* F)(l:uz1 ((algebraMap F (AlgebraicClosure F)).comp η))
 {e p a b c d f g:F[X]}(s:IsCoprime e p)(v:e≠0)(top:768<=max p.natDegree e.natDegree)(dp:p.natDegree<=1202)(de:e.natDegree<=1202)(x:e.natDegree<=560\/e.natDegree+54<=p.natDegree)(y:a.natDegree<=200)(db:b.natDegree<=200)(z:c.natDegree<=200)(dd:d.natDegree<=200)(df:f.natDegree<=200)(dg:g.natDegree<=200)(w:a≠0\/b≠0\/(c≠0/\e.natDegree<=500))(q:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)(o:p*(a^32*(linear η low3)^2+b^32*linear η low3+c^32)=
  e*(linear η rowY*(a^32*(linear η low3)^2+b^32*linear η low3+c^32)+
  (d^32*(linear η low3)^2+f^32*linear η low3+g^32))):False:=by
 let L:=AlgebraicClosure F;let σ:=algebraMap F L;let φ:F[X]→+*L[X]:=mapRingHom σ;have j {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n;have i (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have k (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear;rw[leval_map];have r:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[r];simp[φ]
 apply uAkh (m:=200) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (f:=φ f) (g:=φ g)
   (σ.comp η) l (s.map φ) (j v) (by rwa[i,i]) (by rwa[i]) (by rwa[i]) (by rwa[i,i])
   le_rfl (by rwa[i]) (by rwa[i]) (by rwa[i]) (by rwa[i]) (by rwa[i]) (by rwa[i])
 .rw[i]
  exact w.imp j (fun h=>h.imp j (fun t=>⟨j t.1,t.2⟩))
 .simpa only[map_add,map_mul,map_pow,map_zero,k] using congrArg φ q
 simpa only[map_add,map_mul,map_pow,k] using congrArg φ o
end
