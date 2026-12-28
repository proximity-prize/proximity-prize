import ProximityPrize.SubmissionBinaryLower.BinPack35
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

def Prim67 (a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0→b.eval x=0→c.eval x=0→d.eval x=0→f.eval x=0→g.eval x=0→False

private theorem shortTop {a b c d f g e p h:F[X]}
 (hp:1000≤p.natDegree) (dp:p.natDegree≤1200) (de:e.natDegree≤500)
 (en:e≠0) (dh:h.natDegree=2048)
 (db:b.natDegree≤200) (dc:c.natDegree≤200) (dd:d.natDegree≤200)
 (df:f.natDegree≤200) (dg:g.natDegree≤200) (nz:a≠0∨b≠0∨c≠0)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0) :
 a=0 ∧ b=0 ∧ c≠0 ∧ d≠0 ∧ c.natDegree+2*e.natDegree+2048=d.natDegree+2*p.natDegree:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have sz {q:F[X]} (hq:q.natDegree≤200):(q*e^2).natDegree≤700+e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have bt {q:F[X]} (hq:q.natDegree≤200):(q*p*e).natDegree≤200+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by omega)) le_rfl)
 have dl:(d*p^2).natDegree≤2600:=by apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 have tr:(f*p*e+g*e^2).natDegree≤1900:=
   (natDegree_add_le _ _).trans (max_le ((bt df).trans (by omega)) ((sz dg).trans (by omega)))
 rw[add_assoc (d*p^2)] at low
 have uu:=congrArg natDegree (eq_neg_of_add_eq_zero_left low)
 rw[natDegree_neg] at uu
 have sm: (a*p^2+b*p*e+c*e^2).natDegree≤552:=by
  have bnd: (d*p^2+(f*p*e+g*e^2)).natDegree≤2600:=(natDegree_add_le _ _).trans (max_le dl (by omega))
  by_cases z:a*p^2+b*p*e+c*e^2=0
  ·rw[z,natDegree_zero];omega
  rw[natDegree_mul z hn] at uu;omega
 have za:a=0:=by
  by_contra an
  have dt:=natDegree_mul an (pow_ne_zero 2 pn)
  rw[natDegree_pow] at dt
  have u:=(natDegree_add_le (b*p*e) (c*e^2)).trans (max_le_max (bt db) (sz dc))
  rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt (by omega)] at sm
  omega
 have zb:b=0:=by
  by_contra bn
  have dt:=natDegree_mul (mul_ne_zero bn pn) en
  rw[natDegree_mul bn pn] at dt
  have u:=sz dc
  rw[za,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt (by omega)] at sm
  omega
 have cn:c≠0:=nz.resolve_left (not_not.mpr za) |>.resolve_left (not_not.mpr zb)
 rw[za,zb,zero_mul,zero_mul,zero_mul,zero_add,zero_add,
    natDegree_mul (mul_ne_zero cn (pow_ne_zero _ en)) hn,natDegree_mul cn (pow_ne_zero _ en),natDegree_pow] at uu
 have big:(f*p*e+g*e^2).natDegree<(d*p^2).natDegree:=by
  have:=natDegree_add_le (d*p^2) (f*p*e+g*e^2);omega
 have dn:d≠0:=by intro z;rw[z,zero_mul,natDegree_zero] at big;omega
 rw[natDegree_add_eq_left_of_natDegree_lt big,natDegree_mul dn (pow_ne_zero _ pn),natDegree_pow] at uu
 exact ⟨za,zb,cn,dn,by omega⟩

private theorem smallCoef [IsAlgClosed F] {c d f g e p l y:F[X]}
 (s:Shape l y) (dl:∀x:F,(derivative l).eval x≠0)
 (hp:1000≤p.natDegree) (de:e.natDegree≤500)
 (cp:IsCoprime e p) (en:e≠0) (cn:c≠0) (dn:d≠0) (dv:e∣d)
 (prim:Prim67 0 0 c d f g)
 (top:c.natDegree+2*e.natDegree+2048=d.natDegree+2*p.natDegree)
 (high:p*c^32=e*(y*c^32+(d^32*l^2+f^32*l+g^32))):
 c.natDegree=0 ∧ e.natDegree=0 ∧ p.natDegree=1024 ∧ d.natDegree=0 ∧ f.natDegree≤31 ∧ g.natDegree≤32:=by
 let T:=d^32*l^2+f^32*l+g^32
 have ed:e∣c^32:=cp.dvd_of_dvd_mul_left ⟨_,high⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;rw[z,mul_zero] at mx;exact pow_ne_zero _ cn mx
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  unfold T;linear_combination -high
 have cap:M∣c^2:=by
  classical
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero cn cn)]
  by_cases z:M.eval x=0
  ·have eq:c.eval x=0:=by
    apply eq_zero_of_pow_eq_zero (n:=32)
    rw[←eval_pow,mx,eval_mul,z,mul_zero]
   have pd:=(rootMultiplicity_pos cn).mpr (show c.IsRoot x from eq)
   by_contra! bad
   have v:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
   obtain ⟨dd,df,dg⟩:=flat67 (a:=d) (b:=f) (c:=g) (dl x)
     (dvd_trans v (show M∣T by rw[mt];exact dvd_mul_left _ _))
   exact prim x (by simp) (by simp) eq dd df dg
  rw[rootMultiplicity_eq_zero z];simp
 have dm:=natDegree_le_of_dvd cap (pow_ne_zero _ cn)
 rw[natDegree_pow] at dm
 have me:=congrArg natDegree mx
 rw[natDegree_pow,natDegree_mul en mn] at me
 have dyd:(y*e).natDegree<p.natDegree:=lt_of_le_of_lt natDegree_mul_le (by rw[s.dy];omega)
 have dt:T.natDegree=p.natDegree+M.natDegree:=by
  have ne:p-y*e≠0:=by intro z;have hh:=congrArg natDegree (sub_eq_zero.mp z);omega
  rw[mt,natDegree_mul ne mn,natDegree_sub_eq_left_of_natDegree_lt dyd]
 obtain ⟨bl,dd,df,dg,_⟩:=u5Y s d f g
 have rest:=bl.rest
 change T.natDegree%32=0 ∨ T.natDegree%32=8 ∨ T.natDegree%32=16 at rest
 change 32*d.natDegree≤T.natDegree at dd
 change 32*f.natDegree≤T.natDegree at df
 change 32*g.natDegree≤T.natDegree+32 at dg
 have dd0:=natDegree_le_of_dvd dv dn
 have cz:c.natDegree≤1:=by omega
 have zc:c.natDegree=0:=by omega
 have ez:e.natDegree=0:=by omega
 have pd:p.natDegree=1024:=by omega
 have dz:d.natDegree=0:=by omega
 have f31:f.natDegree≤31:=by
  by_contra! h
  have f32:f.natDegree=32:=by omega
  have fn:f≠0:=by intro z;rw[z,natDegree_zero] at f32;omega
  have nd:=natDegree_mul (pow_ne_zero 32 fn) (show l≠0 by intro z;have:=s.dl;rw[z,natDegree_zero] at this;omega)
  rw[natDegree_pow,s.dl] at nd
  have dl0:(d^32*l^2).natDegree≤32:=by apply natDegree_mul_le.trans;rw[natDegree_pow,natDegree_pow,s.dl,dz]
  unfold T at dt
  have ee0:=natDegree_add_eq_right_of_natDegree_lt (show (d^32*l^2).natDegree < (f^32*l).natDegree by omega)
  have ng:(g^32).natDegree=32*g.natDegree:=by rw[natDegree_pow]
  rw[dom67 (by omega)] at dt
  omega
 have g32:g.natDegree≤32:=by
  have low:(d^32*l^2+f^32*l).natDegree≤1024:=by
   apply (natDegree_add_le _ _).trans;apply max_le <;> apply natDegree_mul_le.trans
   ·rw[natDegree_pow,natDegree_pow,s.dl,dz];omega
   rw[natDegree_pow,s.dl];omega
  by_contra! h
  have ng:(g^32).natDegree=32*g.natDegree:=by rw[natDegree_pow]
  unfold T at dt
  rw[natDegree_add_eq_right_of_natDegree_lt (by omega)] at dt
  omega
 exact ⟨zc,ez,pd,dz,f31,g32⟩

theorem uAmV [IsAlgClosed F] {p e h l y a b c d f g:F[X]}
 (s:Shape l y) (dh:h.natDegree=2048) (dl:∀x:F,(derivative l).eval x≠0)
 (cp:IsCoprime e p) (en:e≠0) (hp:1000≤p.natDegree)
 (dp:p.natDegree≤1200) (de:e.natDegree≤500)
 (db:b.natDegree≤200) (dc:c.natDegree≤200)
 (dd:d.natDegree≤200) (df:f.natDegree≤200) (dg:g.natDegree≤200)
 (nz:a≠0∨b≠0∨c≠0) (prim:Prim67 a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*l^2+b^32*l+c^32)=e*(y*(a^32*l^2+b^32*l+c^32)+(d^32*l^2+f^32*l+g^32))):
 a=0 ∧ b=0 ∧ c.natDegree=0 ∧ e.natDegree=0 ∧ p.natDegree=1024 ∧ d.natDegree=0 ∧ f.natDegree≤31 ∧ g.natDegree≤32:=by
 obtain ⟨za,zb,cn,dn,top⟩:=shortTop hp dp de en dh db dc dd df dg nz low
 subst a; subst b
 simp only[zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] at low high
 have dv:e∣d:=by
  apply (cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine ⟨-(c*e*h+f*p+g*e),?_⟩
  linear_combination low
 exact ⟨rfl,rfl,smallCoef s dl hp de cp en cn dn dv prim top high⟩
theorem uDKZ {d f g t h l y:F[X]} (dt:t.natDegree=1024)
 (dh:(derivative h).natDegree=0) (dy:(derivative y).natDegree=0)
 (dn:derivative l≠0) (dl:(derivative l).natDegree=0)
 (dd:d.natDegree=0) (df:f.natDegree≤31) (dg:g.natDegree≤32)
 (low:h=d*t^2+f*t+g) (high:t=y+(d^32*l^2+f^32*l+g^32)):
 f.natDegree=0:=by
 have ds (x:F[X]):derivative (x^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative x) x,CharTwo.add_self_eq_zero]
 have dd0:derivative d=0:=by
  obtain ⟨r,hr⟩:=natDegree_eq_zero.mp dd
  rw[←hr,derivative_C]
 have d1:derivative h=derivative f*t+f*derivative t+derivative g:=by
  rw[low]
  simp only[map_add,derivative_mul,ds,dd0,zero_mul,mul_zero,zero_add,add_zero]
 have d2:derivative t=derivative y+f^32*derivative l:=by
  conv => lhs;rw[high]
  simp only[map_add,derivative_mul,ds,u0E,zero_mul,mul_zero,zero_add,add_zero]
 by_contra nz
 have fn:f≠0:=by intro z;apply nz;rw[z,natDegree_zero]
 have td:(derivative t).natDegree=32*f.natDegree:=by
  have mul:=(natDegree_mul (pow_ne_zero 32 fn) dn)
  rw[natDegree_pow] at mul
  rw[d2,natDegree_add_eq_right_of_natDegree_lt (by omega),mul,dl,add_zero]
 have tn:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have nf:derivative t≠0:=by intro z;rw[z,natDegree_zero] at td;omega
 have md:=natDegree_mul fn nf
 have gd:=natDegree_derivative_le g
 have sz:(f*derivative t+derivative g).natDegree=(f*derivative t).natDegree:=
   natDegree_add_eq_left_of_natDegree_lt (by omega)
 rw[d1,add_assoc] at dh
 by_cases z:derivative f=0
 ·rw[z,zero_mul,zero_add] at dh;omega
 have vd:=natDegree_mul z tn
 have fd:=natDegree_derivative_le f
 rw[dom67 (p:=derivative f*t) (q:=f*derivative t+derivative g) (by omega)] at dh
 omega


end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end
section
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

def uz1 (η:BF64 →+* F):Prop:=∀ (U:F[X]) (x y:F),
  linear η row21=U+C x*U^32+C y*U^64 → U.natDegree<65536 → False

variable [PerfectRing F 2]
theorem plus32 (a b:F[X]):(a+b)^32=a^32+b^32:=add_pow_char_pow a b 2 5

private theorem join67 {d f g t h y l:F[X]}
 (low:h=d*t^2+f*t+g) (high:t=y+(d^32*l^2+f^32*l+g^32)):
 y+h^32=t+f^32*(l+t^32)+d^32*(l+t^32)^2:=by
 rw[low,plus32,plus32,mul_pow,mul_pow,CharTwo.add_sq]
 linear_combination (norm := (ring_nf;try simp [CharTwo.two_eq_zero])) -high

private theorem uAPg (η:BF64 →+* F):
 linear η row21=linear η low3+(linear η high3)^32:=by
 have j:row21=plus low3 (ucw.shift 5 high3):=by decide +kernel
 unfold linear;rw[j,lplus,lshift];rfl


theorem uBgp (η:BF64 →+* F) (small:uz1 η)
 {d f g t:F[X]} (dt:t.natDegree=1024)
 (dd:d.natDegree=0) (df:f.natDegree≤31) (dg:g.natDegree≤32)
 (low:linear η rowH=d*t^2+f*t+g)
 (high:t=linear η rowY+(d^32*(linear η low3)^2+f^32*linear η low3+g^32)):False:=by
 obtain ⟨r,nr,dr⟩:=u1v η
 have f0:=uDKZ dt (by rw[u0G,natDegree_C]) (by rw[u0G,natDegree_C])
    (by rw[dr];exact C_ne_zero.mpr nr) (by rw[dr,natDegree_C]) dd df dg low high
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp dd
 obtain ⟨v,ve⟩:=natDegree_eq_zero.mp f0
 let l:=linear η low3
 let U:=l+t^32
 apply small U ((v^32)^32) ((u^32)^32)
 ·rw[uAPg,high67,join67 low high,←ue,←ve]
  change l+(t+(C v)^32*U+(C u)^32*U^2)^32=_
  rw[plus32,plus32,mul_pow,mul_pow,map_pow,map_pow,map_pow,map_pow]
  change _=l+t^32+_+_
  ring
 apply lt_of_le_of_lt (natDegree_add_le _ _)
 have dl:l.natDegree=16:=(unt η).dl
 rw[natDegree_pow,dl];omega

private theorem quo67 {c:F[X]} (cn:c≠0) (cz:c.natDegree=0) (u:F[X]):
 ∃v:F[X],u=c*v ∧ u.natDegree=v.natDegree:=by
 obtain ⟨x,hx⟩:=natDegree_eq_zero.mp cz
 have nx:x≠0:=by intro z;apply cn;rw[←hx,z,map_zero]
 exact ⟨C x⁻¹*u,by rw[←hx,←mul_assoc,←map_mul,mul_inv_cancel₀ nx,map_one,one_mul],
    (natDegree_C_mul (inv_ne_zero nx)).symm⟩


theorem unit73 (η:BF64 →+* F) (small:uz1 η) {c d f g p e:F[X]}
 (cn:c≠0) (en:e≠0) (cz:c.natDegree=0) (ez:e.natDegree=0)
 (hp:p.natDegree=1024) (dd:d.natDegree=0) (df:f.natDegree≤31) (dg:g.natDegree≤32)
 (low:c*e^2*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*c^32=e*(linear η rowY*c^32+(d^32*(linear η low3)^2+f^32*linear η low3+g^32))):False:=by
 obtain ⟨t,tp,td⟩:=quo67 en ez p
 obtain ⟨D,du,Dd⟩:=quo67 cn cz d
 obtain ⟨B,bu,Bd⟩:=quo67 cn cz f
 obtain ⟨G,gu,Gd⟩:=quo67 cn cz g
 apply uBgp (d:=D) (f:=B) (g:=G) (t:=t) η small (by omega)
    (by omega) (by omega) (by omega)
 ·apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  rw[du,bu,gu,tp] at low
  rw[←CharTwo.neg_eq (D*t^2+B*t+G)]
  linear_combination low
 apply mul_left_cancel₀ (mul_ne_zero en (pow_ne_zero 32 cn))
 rw[du,bu,gu,tp,mul_pow,mul_pow,mul_pow] at high
 linear_combination high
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

private theorem unU {m:ℕ} {a:F[X]} {x:F} (u:a.eval x=0) (d:a.natDegree≤m):
 ∃r:F[X],a=(Polynomial.X-C x)*r ∧ r.natDegree≤m-1 ∧ (a≠0→0<m):=by
 obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine ⟨r,e,?_⟩
 by_cases zr:r=0
 ·simp [zr] at e
  simp [zr,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) zr,natDegree_X_sub_C] at d
 exact ⟨by omega,fun _=>by omega⟩

theorem uAkh [IsAlgClosed F] [PerfectRing F 2] (η:BF64 →+* F) (small:uz1 η)
 {e p a b c d f g:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:1000≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤1200) (de:e.natDegree≤500) (dm:m≤200)
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m)
 (nz:a≠0∨b≠0∨(c≠0∧e.natDegree≤500))
 (low:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η low3)^2+b^32*linear η low3+c^32)=
  e*(linear η rowY*(a^32*(linear η low3)^2+b^32*linear η low3+c^32)+
  (d^32*(linear η low3)^2+f^32*linear η low3+g^32))):False:=by
 induction m using Nat.strong_induction_on generalizing a b c d f g with
 | ind m ih=>
  by_cases prim:Prim67 a b c d f g
  ·have dl:∀x:F,(derivative (linear η low3)).eval x≠0:=by
    obtain ⟨r,nr,eq⟩:=u1v η
    intro x;rw[eq,eval_C];exact nr
   obtain ⟨za,zb,cz,ez,hp,dd',df',dg'⟩:=uAmV (unt η) (degH67 η) dl
     cp en (by omega) dp de (db.trans dm) (dc.trans dm) (dd.trans dm) (df.trans dm)
     (dg.trans dm) (nz.imp_right (fun h=> h.imp_right And.left)) prim low high
   obtain ⟨cn,es⟩:c≠0∧e.natDegree≤500:=by simpa only[za,zb,ne_eq,not_true_eq_false,false_or] using nz
   apply unit73 η small cn en cz ez hp dd' df' dg'
   ·simpa only[za,zb,zero_mul,zero_add] using low
   simpa only[za,zb,zero_pow (by decide:(32:ℕ)≠0),zero_mul,zero_add] using high
  unfold Prim67 at prim
  push Not at prim
  obtain ⟨x,za,zb,zc,zd,zf,zg,_⟩:=prim
  obtain ⟨A,ea,ua,ha⟩:=unU za da
  obtain ⟨B,eb,ub,hb⟩:=unU zb db
  obtain ⟨C₀,ec,uc,hc⟩:=unU zc dc
  obtain ⟨D,ed,ud,_⟩:=unU zd dd
  obtain ⟨V,ef,uf,_⟩:=unU zf df
  obtain ⟨G,eg,ug,_⟩:=unU zg dg
  have pos:0<m:=nz.elim ha (fun h=>h.elim hb (fun t=>hc t.1))
  apply ih (m-1) (by omega) (by omega) ua ub uc ud uf ug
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
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end EarlierProof

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

theorem uAlB (η:BF64 →+* F) (small:uz1 ((algebraMap F (AlgebraicClosure F)).comp η))
 {e p a b c d f g:F[X]}
 (cp:IsCoprime e p) (en:e≠0) (top:1000≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤1200) (de:e.natDegree≤500)
 (da:a.natDegree≤200) (db:b.natDegree≤200) (dc:c.natDegree≤200)
 (dd:d.natDegree≤200) (df:f.natDegree≤200) (dg:g.natDegree≤200)
 (nz:a≠0∨b≠0∨(c≠0∧e.natDegree≤500))
 (low:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^32*(linear η low3)^2+b^32*linear η low3+c^32)=
  e*(linear η rowY*(a^32*(linear η low3)^2+b^32*linear η low3+c^32)+
  (d^32*(linear η low3)^2+f^32*linear η low3+g^32))):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have nn {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have hd (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have hl (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[cm];simp[φ]
 apply uAkh (m:=200) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (f:=φ f) (g:=φ g)
   (σ.comp η) small (cp.map φ) (nn en) (by rwa[hd,hd]) (by rwa[hd]) (by rwa[hd])
   le_rfl (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd])
 ·rw[hd]
  exact nz.imp nn (fun h=>h.imp nn (fun t=>⟨nn t.1,t.2⟩))
 ·simpa only[map_add,map_mul,map_pow,map_zero,hl] using congrArg φ low
 simpa only[map_add,map_mul,map_pow,hl] using congrArg φ high
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end UnitMap67
end
section
section UnitProject67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem lift67 {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:12800<y.natDegree) (da:a.natDegree≤12800) (k:ℕ) (e:a*x^k+r*y=0):
 a=0∧r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩

private theorem uAD8 {a b c d f x y:F[X]} (cp:IsCoprime y x)
 (dy:12800<y.natDegree)
 (da:a.natDegree≤12800) (db:b.natDegree≤12800) (dc:c.natDegree≤12800)
 (dd:d.natDegree≤12800) (df:f.natDegree≤12800)
 (eq:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0∧b=0∧c=0∧d=0∧f=0:=by
 obtain ⟨za,z⟩:=lift67 (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) cp dy da 4 (by linear_combination eq)
 obtain ⟨zb,z⟩:=lift67 (r:=c*x^2+d*x*y+f*y^2) cp dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=lift67 (r:=d*x+f*y) cp dy dc 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=lift67 (r:=f) cp dy dd 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩

theorem uAXP {A B C₀ D E G a b c d f g x y:F[X]} (cp:IsCoprime y x)
 (top:12800<max x.natDegree y.natDegree)
 (dA:A.natDegree≤6400)
 (dB:B.natDegree≤6400)
 (dC₀:C₀.natDegree≤6400)
 (dD:D.natDegree≤6400)
 (dE:E.natDegree≤6400)
 (dG:G.natDegree≤6400)
 (da:a.natDegree≤6400)
 (db:b.natDegree≤6400)
 (dc:c.natDegree≤6400)
 (dd:d.natDegree≤6400)
 (df:f.natDegree≤6400)
 (dg:g.natDegree≤6400)
 (eq:form65 A B C₀ x y*form65 d f g x y=form65 D E G x y*form65 a b c x y) (l:F[X]):
 form65 A B C₀ l 1*form65 d f g l 1=form65 D E G l 1*form65 a b c l 1:=by
 unfold form65 at *
 let q0:=(A*d)-(D*a)
 have h0:q0.natDegree≤12800:=by
  unfold q0
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dA dd))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dD da))
 let q1:=(A*f+B*d)-(D*b+E*a)
 have h1:q1.natDegree≤12800:=by
  unfold q1
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA df)) (natDegree_mul_le.trans (Nat.add_le_add dB dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD db)) (natDegree_mul_le.trans (Nat.add_le_add dE da))))
 let q2:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have h2:q2.natDegree≤12800:=by
  unfold q2
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dg)) (natDegree_mul_le.trans (Nat.add_le_add dB df)))) (natDegree_mul_le.trans (Nat.add_le_add dC₀ dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD dc)) (natDegree_mul_le.trans (Nat.add_le_add dE db)))) (natDegree_mul_le.trans (Nat.add_le_add dG da))))
 let q3:=(B*g+C₀*f)-(E*c+G*b)
 have h3:q3.natDegree≤12800:=by
  unfold q3
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB dg)) (natDegree_mul_le.trans (Nat.add_le_add dC₀ df))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dc)) (natDegree_mul_le.trans (Nat.add_le_add dG db))))
 let q4:=(C₀*g)-(G*c)
 have h4:q4.natDegree≤12800:=by
  unfold q4
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dC₀ dg))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dG dc))
 have z:q0=0∧q1=0∧q2=0∧q3=0∧q4=0:=by
  rcases lt_max_iff.mp top with u|u
  ·obtain ⟨z4,z3,z2,z1,z0⟩:=uAD8 cp.symm u h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply uAD8 cp u h0 h1 h2 h3 h4
  unfold q0 q1 q2 q3 q4
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end EarlierProof

set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 32 i (p*q^32)=residue 32 i p*q^32:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^32).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 5 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%32=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^32).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 5 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%32≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 32 i p=Polynomial.X^i*q^32:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%32=i
  ·have h:residue 32 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[5]) c
   have d:z^32=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 5
   refine ⟨C z*Polynomial.X^(n/32),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/32*32=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(32:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 32 i p=Polynomial.X^i*q^32∧32*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 32 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega

private theorem project {A B C₀ a b c:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 32 i A=Polynomial.X^i*a^32)
 (eb:residue 32 i B=Polynomial.X^i*b^32)
 (ec:residue 32 i C₀=Polynomial.X^i*c^32):
 residue 32 i (form65 A B C₀ (p^32) (e^32))=Polynomial.X^i*(form65 a b c p e)^32:=by
 unfold form65
 rw[residue_add,residue_add,←pow_mul,←pow_mul, show (32*2:ℕ)=2*32 by decide,
   pow_mul,pow_mul,filterMul,filterMul,filterMul,filterMul,ea,eb,ec]
 rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem uAHX (a b c p e:F[X]):
 (form65 a b c p e)^32=form65 (a^32) (b^32) (c^32) (p^32) (e^32):=by
 unfold form65
 rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem uvW {A B:F[X]} (nz:A≠0∨B≠0):
 ∃ i:ℕ,residue 32 i A≠0∨residue 32 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 32 (x.natDegree%32) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 ·exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩

theorem uAiS [PerfectRing F 2] (η:BF64 →+* F) (block:uz1 ((algebraMap F (AlgebraicClosure F)).comp η))
 {A B C₀ D E G p e:F[X]}
 (dA:A.natDegree≤6032) (dB:B.natDegree≤6032) (dC:C₀.natDegree≤6032)
 (dD:D.natDegree≤6032) (dE:E.natDegree≤6032) (dG:G.natDegree≤6048)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤500)) (dp:p.natDegree≤1200) (de67:e.natDegree≤500) (large:1000≤max p.natDegree e.natDegree)
 (en:e≠0) (cp:IsCoprime (e^32) (p^32))
 (top:12800<max (p^32).natDegree (e^32).natDegree)
 (live:form65 A B C₀ (linear η low3) 1≠0)
 (eq:form65 A B C₀ (p^32) (e^32)*(linear η rowH)^32+form65 D E G (p^32) (e^32)=0)
 (mix:p*form65 A B C₀ (linear η low3) 1=
  e*((linear η rowY)*form65 A B C₀ (linear η low3) 1+form65 D E G (linear η low3) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 32 i A≠0 ∨ residue 32 i B≠0 ∨ (residue 32 i C₀≠0∧e.natDegree≤500):=by
  rcases nz with a|b|⟨c,de⟩
  ·obtain ⟨i,h⟩:=uvW (B:=B) (.inl a)
   exact ⟨i,h.imp_right Or.inl⟩
  ·obtain ⟨i,h⟩:=uvW (A:=A) (.inr b)
   exact ⟨i,h.imp_right Or.inl⟩
  obtain ⟨i,h⟩:=uvW (A:=C₀) (B:=C₀) (.inl c)
  exact ⟨i,h.elim (fun t=>.inr (.inr ⟨t,de⟩)) (fun t=>.inr (.inr ⟨t,de⟩))⟩
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 obtain ⟨g,eg,dg⟩:=root i G
 let h:=linear η rowH
 let y:=linear η rowY
 let l:=linear η low3
 have low:form65 a b c p e*h+form65 d f g p e=0:=by
  have q:=congrArg (residue 32 i) eq
  have rz:residue 32 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,←mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^5)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^5)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^5:ℕ)≠0),show (2^5:ℕ)=32 by decide,
     uAHX,uAHX] at up
 let N:=form65 (a^32) (b^32) (c^32) l 1
 let T:=form65 (d^32) (f^32) (g^32) l 1
 have rel:form65 A B C₀ l 1*T=form65 D E G l 1*N:=by
  apply uAXP cp top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change form65 A B C₀ (p^32) (e^32)*h^32+form65 D E G (p^32) (e^32)=0 at eq
  linear_combination form65 A B C₀ (p^32) (e^32)*up-form65 (a^32) (b^32) (c^32) (p^32) (e^32)*eq
 have link:p*N=e*(y*N+T):=by
  change p*form65 A B C₀ l 1=e*(y*form65 A B C₀ l 1+form65 D E G l 1) at mix
  apply mul_left_cancel₀ live
  change form65 A B C₀ l 1*_=form65 A B C₀ l 1*_
  linear_combination N*mix-e*rel
 have nn:a≠0∨b≠0∨(c≠0∧e.natDegree≤500):=by
  rcases hi with u|v|⟨w,sm⟩
  ·exact .inl (by intro zz;apply u;simp [ea,zz])
  ·exact .inr (.inl (by intro zz;apply v;simp [eb,zz]))
  exact .inr (.inr ⟨by intro zz;apply w;simp[ec,zz],sm⟩)
 have small:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(32:ℕ)) (by decide:0<(32:ℕ))).mp cp
 apply uAlB (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η block small en large dp de67
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn low
 simpa only[N,T,form65,mul_one,one_pow] using link
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end UnitProject67
end
end
