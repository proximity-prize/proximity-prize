import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
import ProximityPrize.SubmissionBinaryLower.AuxBill70
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
def qhB (t R V S A B c m n:K[X]):Fin 7-> K[X]:=
 let H:=R*V
 let L:=R*S.derivative+R.derivative*S
 ![0,(t*H*c).derivative,t*(H*m+L*c),(t*H*B).derivative,
   t*(H*n+L*B),(t*H*A).derivative,t*(L*A)]
theorem qWo (t R V S W xx u n:K[X])
  (sl:xx.derivative=0) (ue:u=xx*V+t*W) (ne:n=R+xx*S):
  let H:=R*V
  let L:=R*S.derivative+R.derivative*S
  H*(t.derivative*n*u+t*(n.derivative*u+n*u.derivative))=
   (t*H).derivative*n*u+t*L*u^2+
   t^2*(L*W*u+R*n*(V.derivative*W+V*W.derivative))+
   t*t.derivative*(R*n*V*W):=by
 dsimp only
 have en:R*n.derivative+R.derivative*n=(R*S.derivative+R.derivative*S)*xx:=by
  rw[ne,derivative_add,derivative_mul,sl]
  linear_combination R*R.derivative*CharTwo.two_eq_zero (R:=K[X])
 have eu:V*u.derivative+V.derivative*u=t*(V.derivative*W+V*W.derivative)+V*t.derivative*W:=by
  rw[ue,derivative_add,derivative_mul,sl,derivative_mul]
  linear_combination V*V.derivative*xx*CharTwo.two_eq_zero (R:=K[X])
 have dn:xx*V=u+t*W:=by rw[ue,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[derivative_mul,derivative_mul]
 linear_combination t*V*u*en+t*R*n*eu+t*u*(R*S.derivative+R.derivative*S)*dn-
  t*n*u*(R.derivative*V+R*V.derivative)*CharTwo.two_eq_zero (R:=K[X])
def zp7 (A B c u n:K[X]):=A*u^4+B*u^2*n^2+c*n^4
theorem raw50 (D:ubN) (t A B m e u n:K[X])
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (graph:liftC D u (n*t)=0):
  Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
  t*n*u*(zp7 A.derivative B.derivative (D.gj 0).derivative u n)+
   (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*zp7 A B (D.gj 0) u n=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 4 tn)
 simp only[liftC,wnC,weI,pa,pb,pm,pe,derivative_mul,ufG,uc9] at graph
 unfold zp7
 linear_combination graph
theorem wz0 (t R V S A B c m e:K[X]) (a b:Fin 7-> K[X]) (i:Fin 7):
  let H:=R*V
  let L:=R*S.derivative+R.derivative*S
  let u:=a i
  let n:=b i
  (projVandermonde a b i ⬝ᵥ qhB t R V S A B c m e) =
   H*(t*n^4*m*u^2+t*n^2*e*u^4+t*n*u*zp7 A.derivative B.derivative c.derivative u n)+
   ((t*H).derivative*n*u+t*L*u^2)*zp7 A B c u n:=by
 norm_num[qhB,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,zp7,derivative_mul]
<;>ring
theorem uAtZ (D:ubN) (t R V S A B m e:K[X]) (a b:Fin 7-> K[X]) (i:Fin 7)
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (graph:liftC D (a i) (b i*t)=0)
  (da:t∣t.derivative*A) (db:t∣t.derivative*B) (dc:t∣t.derivative*D.gj 0)
  (W xx:K[X]) (sl:xx.derivative=0) (ue:a i=xx*V+t*W) (ne:b i=R+xx*S):
  t^2∣(projVandermonde a b i ⬝ᵥ qhB t R V S A B (D.gj 0) m e):=by
 let L:=R*S.derivative+R.derivative*S
 let u:=a i
 let n:=b i
 have H:=qWo t R V S W xx u n sl ue ne
 have d:t∣t.derivative*zp7 A B (D.gj 0) u n:=by
  simp only[zp7,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
   (dvd_mul_of_dvd_left dc _)
 obtain ⟨C₀,h₀⟩:=d
 have fk:=raw50 D t A B m e u n pa pb pm pe tn graph
 rw[wz0]
 refine ⟨-(R*V*(Mi D 0)*n^6+(L*W*u+R*n*(V.derivative*W+V*W.derivative))*zp7 A B (D.gj 0) u n+
  R*n*V*W*C₀),?_⟩
 dsimp only[L,u,n] at *
 linear_combination R*V*fk-(zp7 A B (D.gj 0) (a i) (b i))*H-t*R*(b i)*V*W*h₀
end T47
end
end ubr
section
def wsq (D:ubN) (t:K[X]):Prop:=
 ∃A B m n H L:K[X],D.gj 2=t^4*A/\D.gj 1=t^2*B/\ubr.Mi D 1=t*m/\ubr.Mi D 2=t^3*n/\
 IsCoprime t H/\t^2∣(t*H*A).derivative/\t^2∣(t*H*B).derivative/\t^2∣(t*H*D.gj 0).derivative/\
 t∣H*m+L*D.gj 0/\t∣H*n+L*B/\t∣L*A
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem zCz (x:Pin f w g P Az) (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t):
  wsq (x.d u.z u.hz.mem).D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.VIu x hq rt
 rw[x.m2 _ u.hz.mem] at pe
 rw[x.m1 _ u.hz.mem] at pm
 rw[x.c _ u.hz.mem] at dc
 have l:7<= u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.numer (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (i l:Fin 7) (h:i≠l):IsCoprime (v.t^2) (m l*n i-m i*n l):=by
  exact (u.ncomp hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have ok (i:Fin 7):=T47.uAtZ d.D v.t (p.r u.z) v.V p.r₁ A B M E m n i
  ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb) pm pe v.tn
  ((x.cform p u.z u.hz.mem _ _).symm.trans (u.wvz x (e i).property)) da db dc
  (p.r u.z*w.P (z i)) (C (u.z^q)+C ((z i)^q)) (by simp only[map_add,derivative_C,zero_add]) (by unfold m numer Reduced.u LinearJet.x;ring)
  (by unfold n Pencil.r LinearJet.x;linear_combination -C (u.z^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have sols:=T47.solve m n _ _ cop ok
 have one (R:K[X]) (h:v.t^2∣v.t*R):v.t∣R:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-pow_two])
 exact ⟨A,B,M,E,_,_,(x.a u.z u.hz.mem).symm.trans pa,(x.b u.z u.hz.mem).symm.trans pb,
  pm,pe,rt.symm.mul_right v.cop,sols 5,sols 3,sols 1,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
namespace uez
variable (v:p.Reduced)
section
def gap (z y:K):=LinearJet.x q z+LinearJet.x q y
def mix (z y:K):=j.A*(gap (q:=q) z y)^2*v.V^4+
  f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2
theorem gapn (hq:q=1\/q=2) {y z:K} (ne:y≠z):gap (q:=q) y z≠0:=by
 intro e
 have t:=congrArg (fun p:K[X]=>p^2) e
 unfold gap at t
 change (LinearJet.x q y+LinearJet.x q z)^2=0^2 at t
 rw[add_pow_char _ _ 2,zero_pow (by decide:2≠0)] at t
 apply (uoh hq ne).ne_zero
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 exact t
theorem gapd (z y:K):(gap (q:=q) z y).natDegree=0:=
 Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by simp[LinearJet.x]))
theorem mixlow (hq:q=1\/q=2) {z y:K} (ne:z≠y)
  {d m:ℕ} (a:(p.r z).natDegree=d) (b:(p.r y).natDegree=d)
  (l:(j.Pz z).natDegree<= m) (r:(j.Pz y).natDegree<= m):
  (mix v z y).natDegree<=4*d+4*v.t.natDegree+m:=by
 have eq:gap (q:=q) z y^2*mix v z y=
   p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y:=by
  have e:=v.pol z y
  rw[add_assoc] at e
  have u:=(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  rw[<-u]
  unfold mix LinearJet.Pencil.Reduced.u gap
  ring
 by_cases n:mix v z y=0
 ·rw[n,natDegree_zero];omega
 apply (natDegree_le_of_dvd (dvd_mul_left _ (gap (q:=q) z y^2)) (mul_ne_zero
  (pow_ne_zero 2 (gapn hq ne)) n)).trans
 rw[eq]
 have c (w k:K) (s:(p.r w).natDegree=d) (h:(j.Pz k).natDegree<= m):
   (p.r w^4*v.t^4*j.Pz k).natDegree<=4*d+4*v.t.natDegree+m:=
  natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by simp[s,natDegree_pow])) h)
 exact (natDegree_add_le _ _).trans (max_le (c y z b l) (c z y a r))
theorem cancel (z y w:K):
  mix v z y*p.r w^2+mix v z w*p.r y^2=j.A*v.V^4*gap (q:=q) y w^2*p.r z^2:=by
 have eq:gap (q:=q) z y*p.r w+gap (q:=q) z w*p.r y=gap (q:=q) y w*p.r z:=by
  unfold gap LinearJet.Pencil.r
  linear_combination (LinearJet.x q z*p.r₀+LinearJet.x q y*LinearJet.x q w*p.r₁)*
   CharTwo.two_eq_zero (R:=K[X])
 have e:=congrArg (fun q:K[X]=>q^2) eq
 change (_+_)^2=(_*_)^2 at e
 rw[add_pow_char _ _ 2] at e
 unfold mix
 linear_combination j.A*v.V^4*e+
  f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2*p.r w^2*CharTwo.two_eq_zero (R:=K[X])
end
section
theorem triple (hq:q=1\/q=2) {z y x:K}
  (zn:p.Good z) (yn:p.Good y)
  (zy:z≠y) (zx:z≠x) (yx:y≠x) {d m:ℕ}
  (a:(p.r z).natDegree=d) (b:(p.r y).natDegree=d) (c:(p.r x).natDegree=d)
  (l:(j.Pz z).natDegree<= m) (r:(j.Pz y).natDegree<= m) (s:(j.Pz x).natDegree<= m)
  (vn:v.V≠0):
  j.A.natDegree+4*v.V.natDegree<=4*d+4*v.t.natDegree+m/\
  f.H.natDegree+p.g.natDegree+2*v.V.natDegree<=2*v.t.natDegree+m:=by
 have E:=mixlow v hq zy a b l r
 have F:=mixlow v hq zx a c l s
 have v4n:=pow_ne_zero 4 vn
 have un:=mul_ne_zero j.an v4n
 have R:=(natDegree_add_le _ _).trans (max_le_max
  (natDegree_mul_le.trans (Nat.add_le_add E (le_refl (p.r x^2).natDegree)))
  (natDegree_mul_le.trans (Nat.add_le_add F (le_refl (p.r y^2).natDegree))))
 rw[cancel,natDegree_mul (mul_ne_zero un (pow_ne_zero 2 (gapn hq yx))) (pow_ne_zero 2 zn.rn),
  natDegree_mul un (pow_ne_zero 2 (gapn hq yx)),natDegree_mul j.an v4n] at R
 simp only[natDegree_pow,gapd,a,b,c] at R
 have base:j.A.natDegree+4*v.V.natDegree<=4*d+4*v.t.natDegree+m:=by omega
 have K₁:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
  (p:=j.A) (q:=gap (q:=q) z y^2)) (le_refl (v.V^4).natDegree))
 have L:=(natDegree_sub_le _ _).trans (max_le_max E K₁)
 unfold mix at L
 rw[add_sub_cancel_left] at L
 have n₀:=mul_ne_zero f.hn p.gn
 have n₁:=mul_ne_zero n₀ (pow_ne_zero 2 v.tn)
 have n₂:=mul_ne_zero n₁ (pow_ne_zero 2 vn)
 have n₃:=mul_ne_zero n₂ (pow_ne_zero 2 zn.rn)
 rw[natDegree_mul n₃ (pow_ne_zero 2 yn.rn),natDegree_mul n₂ (pow_ne_zero 2 zn.rn),
  natDegree_mul n₁ (pow_ne_zero 2 vn),natDegree_mul n₀ (pow_ne_zero 2 v.tn),
  natDegree_mul f.hn p.gn] at L
 simp only[natDegree_pow,gapd,a,b] at L
 exact ⟨base,by omega⟩
def excess (v:p.Reduced) (z:K):=v.V.natDegree-((p.r z).natDegree+v.t.natDegree+wY)
def safe (v:p.Reduced) (g:Model u₀ u₁ q) (z:K):Prop:=
 (f.a z).natDegree+4*excess v z<= g.WF-5242874/\
 (f.H*f.b z).natDegree+2*excess v z<= g.WF-5242874+2*wY
end
section
theorem qWW (X₀:Pin f w g P Az) (hq:q=1\/q=2) (u:p.zos) {z y x:K}
  (zn:z∈u.U) (yn:y∈u.U) (xn:x∈u.U)
  (zy:z≠y) (zx:z≠x) (yx:y≠x)
  (hy:(j.h z).natDegree<=(j.h y).natDegree)
  (hx:(j.h z).natDegree<=(j.h x).natDegree):safe v g z:=by
 let k:=g.WF-5242874
 let m:=k+4*wY-(j.h z).natDegree
 have axis (w:K) (h:w∈u.U):(f.a w).natDegree<= k/\
   (f.H*f.b w).natDegree<= k+2*wY/\(f.c w).natDegree<= k+4*wY:=by
  have mem:=(u.good w h).mem
  have d:=degABC (X₀.d w mem).D
  rw[<-X₀.a,<-X₀.b,<-X₀.c,cost,(X₀.d w mem).weight] at d
  have c:g.WF+1-5*wY=k:=by
   change g.WF.succ-(5242874:ℕ).succ=g.WF-5242874
   exact Nat.succ_sub_succ _ _
  rwa [c] at d
 have low (w:K) (h:w∈u.U) (hh:(j.h z).natDegree<=(j.h w).natDegree):(j.Pz w).natDegree<= m:=by
  have t:=(axis w h).2.2
  have mem:=(u.good w h).mem
  by_cases zero:j.Pz w=0
  ·simp[zero]
  rw[show f.c w=j.h w*j.Pz w from j.ec w mem,natDegree_mul (j.hn w mem) zero] at t
  unfold m
  omega
 have a:=axis z zn
 unfold safe
 by_cases e:excess v z=0
 ·rw[e];exact ⟨by simpa [k] using a.1,by simpa [k] using a.2.1⟩
 have vn:v.V≠0:=by intro t;simp[excess,t] at e
 have zg:=u.good z zn
 obtain ⟨E,F⟩:=triple v hq zg (u.good y yn) zy zx yx rfl (u.same y yn z zn)
  (u.same x xn z zn) (low z zn le_rfl) (low y yn hy) (low x xn hx) vn
 have h:=j.hn _ zg.mem
 have ad:(f.a z).natDegree=(j.h z).natDegree+j.A.natDegree:=by rw[j.ea _ zg.mem,natDegree_mul h j.an]
 have bd:(f.H*f.b z).natDegree=f.H.natDegree+((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree):=by
  rw[p.br _ zg.mem,natDegree_mul f.hn
   (mul_ne_zero (mul_ne_zero h p.gn) (pow_ne_zero _ zg.rn)),
   natDegree_mul (mul_ne_zero h p.gn) (pow_ne_zero _ zg.rn),
   natDegree_mul h p.gn,natDegree_pow]
 unfold m at E F
 unfold k at E F a
 unfold excess at e ⊢
 omega
theorem roof (X₀:Pin f w g P Az) (hq:q=1\/q=2) (u:p.zos):
  ∃U⊆u.U,u.U.card<= U.card+2/\∀z∈U,safe v g z:=by
 let L:=u.U.filter (fun z=>¬safe v g z)
 have k:L.card<=2:=by
  by_contra! h
  obtain ⟨z,hz,m⟩:=Finset.exists_min_image L (fun x=>(j.h x).natDegree)
   (Finset.card_pos.mp (by omega))
  have l:=Finset.card_erase_add_one hz
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<(L.erase z).card)
  have r:=Finset.card_erase_add_one hy
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0<((L.erase z).erase y).card)
  obtain ⟨yx,hx⟩:=Finset.mem_erase.mp hx
  obtain ⟨zx,cx⟩:=Finset.mem_erase.mp hx
  obtain ⟨zy,cy⟩:=Finset.mem_erase.mp hy
  obtain ⟨cz,n⟩:=Finset.mem_filter.mp hz
  exact n (qWW v X₀ hq u cz (Finset.mem_filter.mp cy).1 (Finset.mem_filter.mp cx).1
   zy.symm zx.symm yx.symm (m y cy) (m x cx))
 refine ⟨u.U.filter (safe v g),Finset.filter_subset _ _,?_,fun _ h=>(Finset.mem_filter.mp h).2⟩
 have:=Finset.card_filter_add_card_filter_not (s:=u.U) (safe v g)
 unfold L at k
 omega
end
end uez
end LinearJet.Pencil.Reduced
namespace unc
theorem swap (L:Finset K) (l:L.Nonempty) (M:ℕ)
  (ok:K-> K-> Prop) [∀z y,Decidable (ok z y)]
  (v:∀y∈L,∃V⊆L,L.card<= V.card+M/\∀z∈V,ok z y):
  ∃z∈L,∃V⊆L,L.card<= V.card+M/\∀y∈V,ok z y:=by
 let c:=fun z=>(L.filter (fun y=>ok z y)).card
 let d:=fun y=>(L.filter (fun z=>ok z y)).card
 have eq:(∑z∈L,c z)=∑y∈L,d y:=by
  unfold c d
  simp only[Finset.card_eq_sum_ones,Finset.sum_filter]
  rw[Finset.sum_comm]
 obtain ⟨z,hz,b⟩:=Finset.exists_max_image L c l
 have e:L.card*L.card<= L.card*(c z+M):=by
  calc
   _ = ∑ _y∈L,L.card:=by simp
   _ <= ∑ y∈L,(d y+M):=Finset.sum_le_sum fun y hy=>by
    obtain ⟨V,sub,sz,t⟩:=v y hy
    exact sz.trans (Nat.add_le_add_right
     (Finset.card_le_card (fun x hx=>Finset.mem_filter.mpr ⟨sub hx,t _ hx⟩:V⊆_)) _)
   _ = ∑ a∈L,(c a+M):=by rw[Finset.sum_add_distrib,Finset.sum_add_distrib,eq]
   _ <= ∑ _a∈L,(c z+M):=Finset.sum_le_sum fun a ha=>Nat.add_le_add_right (b _ ha) _
   _=_:=by simp
 exact ⟨z,hz,L.filter (fun y=>ok z y),Finset.filter_subset _ _,
  Nat.le_of_mul_le_mul_left e (Finset.card_pos.mpr l),fun _ h=>(Finset.mem_filter.mp h).2⟩
def graph (w:f.Rich) (z:K):=f.a z*(w.P z)^4+f.H*f.b z*(w.P z)^2+f.c z
theorem deg (w:f.Rich) (y:K) (hy:y∈S):(graph w y).natDegree<=4565409:=by
 apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ((f.cd y hy).trans (by decide))
 ·apply natDegree_mul_le.trans
  have:=f.ad y hy
  rw[natDegree_pow]
  have:=w.pd y hy
  omega
 ·apply natDegree_mul_le.trans
  have:=(natDegree_mul_le (p:=f.H) (q:=f.b y)).trans (Nat.add_le_add f.hu (f.bd y hy))
  rw[natDegree_pow]
  have:=w.pd y hy
  omega
end unc
namespace LinearJet.Pencil.Reduced
variable (v:p.Reduced)
open unc
structure Chosen {v:p.Reduced} {w:f.Rich} (u:v.Equiv w) (g:Model u₀ u₁ q) (B:K-> K[X]):Prop where
 rn:IsCoprime (p.r u.z) Ndom
 rt:IsCoprime (p.r u.z) v.t
 ra:IsCoprime (p.r u.z) j.A
 safe:uez.safe v g u.z
 cover: ∃U⊆u.V,u.V.card<= U.card+55000000/\
  ∀y∈U,IsCoprime (p.r u.z) (p.xh y*graph w y*B y)/\uez.safe v g y
theorem uBdV (w:f.Rich) (wide:f.Wider) (hq:q=1\/q=2) (u:p.zos)
  (pin:Pin f w g P Az) (pa:udK.ueG S 84 f.a) (B:K-> K[X]) (ok:∀y:K,p.Good y-> B y≠0/\(B y).natDegree<=40000000):
  ∃e:v.Equiv w,Chosen e g B:=by
 have sz:=u.size
 have cost:=u.loss
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0< u.U.card)
 have nx:p.xh x≠0:=mul_ne_zero (j.hn x (u.good x hx).mem) (u.good x hx).rn
 obtain ⟨F₀,fsub,fsz,roof⟩:=uez.roof v pin hq u
 obtain ⟨W,subF,szW,cop⟩:=p.clean hq F₀ _ nx
 have sub:=subF.trans fsub
 have:=p.xhd (u.good x hx)
 have nn:Ndom≠0:=by
  intro e
  simpa [e] using udu
 obtain ⟨L,sl,szl,cl⟩:=p.clean hq W _ (mul_ne_zero nn (mul_ne_zero v.tn j.an))
 have td:=v.td wide (u.good x hx)
 have ad:=j.ad
 rw[natDegree_mul nn (mul_ne_zero v.tn j.an),natDegree_mul v.tn j.an,udu] at szl
 have lu:L⊆u.U:=sl.trans sub
 have lo (y:K) (hy:y∈L):
   ∃W⊆L,L.card<= W.card+(315504+4565409+40000000)/\∀z∈W,IsCoprime (p.r z) (p.xh y*graph w y*B y):=by
  have gh:=u.good y (lu hy)
  have xn:p.xh y≠0:=mul_ne_zero (j.hn y gh.mem) gh.rn
  have fn:graph w y≠0:=w.fn y gh.mem
  obtain ⟨bn,bd⟩:=ok y gh
  obtain ⟨V,st,k,l⟩:=p.clean hq L _ (mul_ne_zero (mul_ne_zero xn fn) bn)
  rw[natDegree_mul (mul_ne_zero xn fn) bn,natDegree_mul xn fn] at k
  have:=p.xhd gh
  have:=unc.deg w y gh.mem
  exact ⟨V,st,by omega,l⟩
 obtain ⟨z,hzL,V,sv,szv,gv⟩:=unc.swap L (Finset.card_pos.mp (by omega)) (315504+4565409+40000000)
  (fun z y=>IsCoprime (p.r z) (p.xh y*graph w y*B y)) lo
 have hz':=sl hzL
 have hz:=sub hz'
 have zg:=u.good z hz
 have reg:=p.qQX z x (u.flat z hz x hx) (cop z hz')
 obtain ⟨F,fd,fe⟩:=pa (f.a z).natDegree
 have n:(f.a z).coeff (f.a z).natDegree≠0:=leadingCoeff_ne_zero.mpr (f.an z zg.mem)
 have fn:F≠0:=by
  intro e
  exact n ((fe z zg.mem).trans (by rw[e,eval_zero]))
 have fc:F.roots.toFinset.card<=84:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans fd)
 let A0:=u.U \ F.roots.toFinset
 have low(x:K)(hx:x∈A0):(j.h z).natDegree<=(j.h x).natDegree:=by
  obtain ⟨hv,hn⟩:=Finset.mem_sdiff.mp hx
  have mem:=(u.good x hv).mem
  have d:(f.a z).natDegree<=(f.a x).natDegree:=by
   by_contra! h
   apply hn
   rw[Multiset.mem_toFinset,mem_roots fn]
   exact (fe x mem).symm.trans (coeff_eq_zero_of_natDegree_lt h)
  rw[j.ea _ zg.mem,j.ea _ mem,natDegree_mul (j.hn z zg.mem) j.an,natDegree_mul (j.hn x mem) j.an] at d
  lia
 have l:u.U.card<= A0.card+84:=by
  have e:=Finset.card_sdiff_add_card_inter u.U F.roots.toFinset
  have c:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=u.U) (s₂:=F.roots.toFinset))).trans fc
  unfold A0
  omega
 have pr:A0⊆u.U:=Finset.sdiff_subset
 let strip (y:K) (hy:y∈A0):p.Strip z y:=Classical.choice (u.strip z hz y (pr hy))
 have solve (T:Finset K) (ss:T⊆A0) (sz:48000000<= T.card) (loss:S.card<= T.card+510000000)
   (ce:∀y∈T,v.cE w z y=0): ∃e:v.Equiv w,Chosen e g B:=
  have sub:T⊆u.U:=ss.trans pr
  ⟨⟨z,T,sz,loss,zg,reg,fun y hy=>u.good y (sub hy),fun y hy=>u.same z hz y (sub hy),
   fun y hy=>u.flat z hz y (sub hy),fun y hy=>u.strip z hz y (sub hy),ce,fun y hy=>v.azero w wide zg
    (u.good y (sub hy)) (u.same z hz y (sub hy)) (u.flat z hz y (sub hy)) (low y (ss hy)) (strip y (ss hy)) (ce y hy)⟩,
    (cl z hzL).of_mul_right_left,(cl z hzL).of_mul_right_right.of_mul_right_left,
    (cl z hzL).of_mul_right_right.of_mul_right_right,roof _ (subF hz'),T∩V,Finset.inter_subset_left,by
     have le:=Finset.card_le_card (Finset.union_subset sub (sv.trans lu))
     have eq:=Finset.card_union_add_card_inter T V
     change T.card<=(T∩V).card+55000000
     omega,fun y hy=>⟨gv y (Finset.mem_inter.mp hy).2,roof y (subF (sl (sv (Finset.mem_inter.mp hy).2)))⟩⟩
 by_cases all: ∀y∈A0,v.cE w z y=0
 ·exact solve A0 Finset.Subset.rfl (by omega) (by omega) all
 push Not at all
 obtain ⟨t,ht,et⟩:=all
 obtain ⟨a⟩:=v.ratio w zg (u.good t (pr ht)) (u.same z hz t (pr ht)) (u.flat z hz t (pr ht)) (low t ht) (strip t ht)
 obtain ⟨T,st,szT,ct⟩:=p.clean hq A0 _ (a.dn et)
 have:=a.dsmall wide
 apply solve T st (by omega) (by omega)
 intro y hy
 obtain ⟨b⟩:=v.ratio w zg (u.good y (pr (st hy))) (u.same z hz y (pr (st hy))) (u.flat z hz y (pr (st hy))) (low y (st hy)) (strip y (st hy))
 by_contra n
 exact b.jvW a wide reg (ct y hy) n
end LinearJet.Pencil.Reduced
namespace unc
theorem separate (R H:K[X]) (n:H≠0) (k:ℕ) (d:H.natDegree<= k):
  ∃U V:K[X],H=U*V/\U∣R^k/\IsCoprime R V:=by
 induction k generalizing H with
 | zero=>
  have u:IsUnit H:=(unit47 n).mpr (by omega)
  obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp u
  exact ⟨1,H,by simp,one_dvd _,0,b,by rw[zero_mul,zero_add,mul_comm,hb]⟩
 | succ k ih=>
  obtain ⟨g,r,t,gn,c,er,et⟩:=udK.split_pair (A:=R) (B:=H) (Or.inr n)
  by_cases h:g.natDegree=0
  ·obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp ((unit47 gn).mpr h)
   have cp:IsCoprime g t:=⟨b,0,by rw[zero_mul,add_zero,mul_comm,hb]⟩
   refine ⟨g,t,et,(show g∣R from ⟨r,er⟩).trans (dvd_pow_self _ (by omega)),?_⟩
   rw[er]
   exact cp.mul_left c
  ·have nt:=right_ne_zero_of_mul (et ▸ n:g*t≠0)
   rw[et,natDegree_mul gn nt] at d
   obtain ⟨U,V,e,a,b⟩:=ih t nt (by omega)
   exact ⟨g*U,V,by rw[et,e,mul_assoc],by rw[pow_succ'];exact mul_dvd_mul ⟨r,er⟩ a,b⟩
end unc
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open unc
theorem xkH (x:Pin f w g P Az) {y:K} (hy:y∈u.V)
  (cop:IsCoprime (p.r u.z) (p.xh y)) {U:K[X]} (hu:U∣j.h u.z) (ur:U∣p.r u.z^98000):
  p.r u.z^20*U^9∣(x.d u.z u.hz.mem).D.ResY:=by
 have d:IsCoprime U (p.xh y):=(show IsCoprime (p.r u.z^98000) (p.xh y) from cop.pow_left).of_isCoprime_of_dvd_left ur
 have ct:IsCoprime (p.r u.z^20*U^9) ((j.h y)^9*(p.r y)^20):=
  ((cop.of_mul_right_left.pow).mul_right cop.of_mul_right_right.pow).mul_left
  ((d.of_mul_right_left.pow).mul_right d.of_mul_right_right.pow)
 apply ct.dvd_of_dvd_mul_left
 rw[<-u.resmove x hy,mul_comm (j.h u.z^9)]
 exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd hu _)) _
theorem zJ7 (p:j.Pencil) (w:f.Rich) {y:K} (hy:y∈S):
  graph w y=j.h y*p.form y (w.P y) 1:=by
 rw[graph,j.ea _ hy,p.br _ hy,show f.c y=j.h y*j.Pz y from j.ec y hy,
  LinearJet.Pencil.form]
 ring
theorem qxD (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  weI (x.d u.z u.hz.mem).D (u.numer y) (u.denom y)=
   j.h u.z*((p.r u.z)^4*v.t^4*p.form y (w.P y) 1):=by
 rw[<-x.hform p,<-v.zmA y u.z,mul_one,mul_one]
 have e:v.u y u.z=v.u u.z y:=by unfold LinearJet.Pencil.Reduced.u;rw[add_comm]
 rw[e]
 rfl
theorem hprofile (x:Pin f w g P Az) {B:K-> K[X]} (ch:Chosen u g B) {y:K} (hy:y∈u.V)
  (cop:IsCoprime (p.r u.z) (graph w y)) {U l:K[X]} (hu:j.h u.z=U*l) (hc:IsCoprime (p.r u.z) l):
  let b:=weI (x.d u.z u.hz.mem).D (u.numer y) (u.denom y)
  b≠0/\∃M:K[X],b=p.r u.z^4*U*M/\IsCoprime M (p.r u.z):=by
 have n:=w.fn y (u.good y hy).mem
 change graph w y≠0 at n
 rw[zJ7 p w (u.good y hy).mem] at n cop
 dsimp only
 rw[u.qxD x hy]
 refine ⟨mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
  (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n)),
  l*v.t^4*p.form y (w.P y) 1,by rw[hu];ring,?_⟩
 exact ((hc.mul_right ch.rt.pow_right).mul_right cop.of_mul_right_right).symm
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I-> K} {g:Model u₀ u₁ q} {P:K-> K[X]} {Az:K-> Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
namespace uez
section
theorem uBhN {M₀ M₁ M₂ A B C P₀ Q₀:K[X]} {W d ix w:ℕ}
  (pn:P₀≠0) (qn:Q₀≠0) (pd:P₀.natDegree=d+w+ix) (qd:Q₀.natDegree=d)
  (md:M₀.natDegree<= W)
  (ad:A.natDegree+4*(w+ix)+w<= W+1)
  (bd:B.natDegree+2*(w+ix)+w<= W+1)
  (cd:C.natDegree+w<= W+1)
  (e:(Q₀^6*M₀+Q₀^4*M₁*P₀^2+Q₀^2*M₂*P₀^4+
   (Q₀*P₀*(A*P₀^4+B*P₀^2*Q₀^2+C*Q₀^4)).derivative).natDegree<=6*d+W):
  (Q₀^2*M₁+P₀^2*M₂).natDegree+2*w+ix<= W+2*d:=by
 let L:=Q₀^2*M₁+P₀^2*M₂
 let G:=A*P₀^4+B*P₀^2*Q₀^2+C*Q₀^4
 have ga:(A*P₀^4).natDegree+w<= W+1+4*d:=by
  have:=natDegree_mul_le (p:=A) (q:=P₀^4)
  rw[natDegree_pow] at this
  lia
 have gb:(B*P₀^2*Q₀^2).natDegree+w<= W+1+4*d:=by
  have k:=natDegree_mul_le (p:=B*P₀^2) (q:=Q₀^2)
  have h:=natDegree_mul_le (p:=B) (q:=P₀^2)
  rw[natDegree_pow] at k h
  lia
 have gc:(C*Q₀^4).natDegree+w<= W+1+4*d:=by
  have:=natDegree_mul_le (p:=C) (q:=Q₀^4)
  rw[natDegree_pow] at this
  lia
 have gg:G.natDegree+w<= W+1+4*d:=by
  have h:=(natDegree_add_le (A*P₀^4+B*P₀^2*Q₀^2) (C*Q₀^4)).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
  dsimp[G]
  lia
 have pdg:(Q₀*P₀*G).derivative.natDegree<= W+6*d+ix:=by
  by_cases h:(Q₀*P₀*G).natDegree=0
  ·simp[derivative_of_natDegree_zero h]
  have:=natDegree_derivative_lt h
  have:=natDegree_mul_le (p:=Q₀*P₀) (q:=G)
  have:=natDegree_mul_le (p:=Q₀) (q:=P₀)
  lia
 have c0:(Q₀^6*M₀).natDegree<= W+6*d:=by
  have:=natDegree_mul_le (p:=Q₀^6) (q:=M₀)
  rw[natDegree_pow] at this
  lia
 have lp:(Q₀^2*P₀^2*L).natDegree<=6*d+W+ix:=by
  have eq:Q₀^2*P₀^2*L=Q₀^6*M₀+Q₀^4*M₁*P₀^2+Q₀^2*M₂*P₀^4+
    (Q₀*P₀*G).derivative-(Q₀^6*M₀+(Q₀*P₀*G).derivative):=by
   unfold L
   ring
  rw[eq]
  exact (natDegree_sub_le _ _).trans (max_le (e.trans (by lia))
   ((natDegree_add_le _ _).trans (max_le (by lia) (by lia))))
 by_cases ln:L=0
 ·change L.natDegree+_+_<=_
  rw[ln,natDegree_zero]
  lia
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero 2 qn) (pow_ne_zero 2 pn)) ln,
  natDegree_mul (pow_ne_zero 2 qn) (pow_ne_zero 2 pn),natDegree_pow,natDegree_pow] at lp
 change L.natDegree+_+_<=_
 lia
end
section
theorem uDbQ {M₁ M₂ P₁ Q₁ P₂ Q₂:K[X]} {W d ix w:ℕ}
  (b:4*(w+ix)<= W) (pd₁:P₁.natDegree=d+w+ix) (qd₁:Q₁.natDegree=d)
  (pd₂:P₂.natDegree=d+w+ix) (qd₂:Q₂.natDegree=d)
  (dn:P₁*Q₂+P₂*Q₁≠0) (dd:(P₁*Q₂+P₂*Q₁).natDegree=2*d+w+ix)
  (s₁:(Q₁^2*M₁+P₁^2*M₂).natDegree+2*w+ix<= W+2*d)
  (s₂:(Q₂^2*M₁+P₂^2*M₂).natDegree+2*w+ix<= W+2*d):
  M₁.natDegree+2*w+ix<= W/\M₂.natDegree+4*w+3*ix<= W:=by
 let L₁:=Q₁^2*M₁+P₁^2*M₂
 let L₂:=Q₂^2*M₁+P₂^2*M₂
 let D:=P₁*Q₂+P₂*Q₁
 have cap (u v:K[X]) (k:ℕ) (u0:u.natDegree=k) (v0:v.natDegree=k):
   (u^2*L₂+v^2*L₁).natDegree+2*w+ix<= W+2*d+2*k:=by
  have:=(natDegree_add_le (u^2*L₂) (v^2*L₁)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  rw[natDegree_pow,natDegree_pow] at this
  change L₁.natDegree+2*w+ix<= W+2*d at s₁
  change L₂.natDegree+2*w+ix<= W+2*d at s₂
  lia
 constructor
 ·by_cases n:M₁=0
  ·rw[n,natDegree_zero];lia
  have h:=(cap P₁ P₂ _ pd₁ pd₂)
  have e:P₁^2*L₂+P₂^2*L₁=D^2*M₁:=by
   unfold L₁ L₂ D
   rw[add_pow_char _ _ 2]
   linear_combination P₁^2*P₂^2*M₂*CharTwo.two_eq_zero (R:=K[X])
  rw[e,natDegree_mul (pow_ne_zero 2 dn) n,natDegree_pow,dd] at h
  lia
 ·by_cases n:M₂=0
  ·rw[n,natDegree_zero];lia
  have h:=(cap Q₁ Q₂ _ qd₁ qd₂)
  have e:Q₁^2*L₂+Q₂^2*L₁=D^2*M₂:=by
   unfold L₁ L₂ D
   rw[add_pow_char _ _ 2]
   linear_combination Q₁^2*Q₂^2*M₁*CharTwo.two_eq_zero (R:=K[X])
  rw[e,natDegree_mul (pow_ne_zero 2 dn) n,natDegree_pow,dd] at h
  lia
end
section
variable (v:p.Reduced)
theorem uBPb (z y x:K):
  p.r y*v.t*v.u z x+v.u z y*(p.r x*v.t)=p.r z*v.t*v.u y x:=by
 have t:=show gap (q:=q) z y*p.r x+gap (q:=q) z x*p.r y=gap (q:=q) y x*p.r z by
  unfold gap LinearJet.Pencil.r
  linear_combination (LinearJet.x q z*p.r₀+LinearJet.x q y*LinearJet.x q x*p.r₁)*
   CharTwo.two_eq_zero (R:=K[X])
 unfold gap at t
 unfold LinearJet.Pencil.Reduced.u
 linear_combination v.V*v.t*t
variable {v}
theorem uAsP (u:v.Equiv w) {y:K} (hy:y=u.z\/y∈u.V) (x:K):
  (j.h u.z^2*(p.r u.z*v.t)^6)*p.con w y (v.u y x) (p.r x*v.t)=
  (p.xh u.z*v.t^6*p.con w u.z (v.u u.z x) (p.r x*v.t))*(p.xh y*p.r y^4):=by
 rcases hy with rfl|hy
 ·unfold LinearJet.Pencil.xh
  ring
 have h:=u.pull y hy (v.u u.z x) (p.r x*v.t)
 rw[uBPb,p.zmp] at h
 linear_combination h
theorem uBjW (u:v.Equiv w) {y x:K} (hy:y=u.z\/y∈u.V) (hx:x∈u.V):
  (p.xh x*p.r x^4)*p.con w y (v.u y x) (p.r x*v.t)=
  (p.xh y*p.r y^4)*((p.r x*v.t)^6*w.M0 x):=by
 have q:=(uAsP u hy x)
 have r:=(uAsP u (Or.inr hx) x)
 have xx:v.u x x=0:=by
  unfold LinearJet.Pencil.Reduced.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 have z:p.con w x (v.u x x) (p.r x*v.t)=(p.r x*v.t)^6*w.M0 x:=by
  simp[xx,LinearJet.Pencil.con]
 rw[z] at r
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (j.hn u.z u.hz.mem))
  (pow_ne_zero 6 (mul_ne_zero u.hz.rn v.tn)))
 linear_combination (p.xh x*p.r x^4)*q-(p.xh y*p.r y^4)*r
theorem uAsk (u:v.Equiv w) {y x:K} (hy:y=u.z\/y∈u.V) (hx:x∈u.V)
  (yn:p.Good y) (sm:(p.r y).natDegree=(p.r x).natDegree)
  (hh:(j.h y).natDegree<=(j.h x).natDegree) (W:ℕ) (d:(w.M0 x).natDegree<= W):
  (p.con w y (v.u y x) (p.r x*v.t)).natDegree <=
   6*((p.r x).natDegree+v.t.natDegree)+W:=by
 by_cases n:p.con w y (v.u y x) (p.r x*v.t)=0
 ·simp[n]
 have h:=congrArg natDegree (uBjW u hy hx)
 have rn:=(u.good x hx).rn
 have hn:=j.hn _ (u.good x hx).mem
 have xx:p.xh x≠0:=mul_ne_zero hn rn
 have L:=h.le.trans (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
 rw[natDegree_mul (mul_ne_zero xx (pow_ne_zero 4 rn)) n,natDegree_mul xx (pow_ne_zero 4 rn),
  natDegree_pow,natDegree_pow,natDegree_pow,LinearJet.Pencil.xh,LinearJet.Pencil.xh,
  natDegree_mul hn rn,natDegree_mul (j.hn y yn.mem) yn.rn,natDegree_mul rn v.tn] at L
 lia
end
section
theorem uAuK (u:v.Equiv w) (a:udK.ueG S 84 f.a) {z:K} (hz:z∈S):
  ∃ x∈u.V,∃ y∈u.V,z≠x/\z≠y/\x≠y/\(j.h z).natDegree<=(j.h x).natDegree/\
    (j.h z).natDegree<=(j.h y).natDegree:=by
 obtain ⟨F,fd,fe⟩:=a (f.a z).natDegree
 have n:(f.a z).coeff (f.a z).natDegree≠0:=leadingCoeff_ne_zero.mpr (f.an z hz)
 have fn:F≠0:=by
  intro e
  exact n ((fe z hz).trans (by rw[e,eval_zero]))
 have fc:F.roots.toFinset.card<=84:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans fd)
 let L:=u.V \ F.roots.toFinset
 have low(x:K)(hx:x∈L):(j.h z).natDegree<=(j.h x).natDegree:=by
  obtain ⟨hv,hn⟩:=Finset.mem_sdiff.mp hx
  have mem:=(u.good x hv).mem
  have d:(f.a z).natDegree<=(f.a x).natDegree:=by
   by_contra! h
   apply hn
   rw[Multiset.mem_toFinset,mem_roots fn]
   exact (fe x mem).symm.trans (coeff_eq_zero_of_natDegree_lt h)
  rw[j.ea _ hz,j.ea _ mem,natDegree_mul (j.hn z hz) j.an,natDegree_mul (j.hn x mem) j.an] at d
  lia
 have l:u.V.card<= L.card+84:=by
  have e:=Finset.card_sdiff_add_card_inter u.V F.roots.toFinset
  have c:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=u.V) (s₂:=F.roots.toFinset))).trans fc
  unfold L
  lia
 have:=u.size
 have sz:2<=(L.erase z).card:=by
   by_cases h:z∈L
   ·have:=Finset.card_erase_add_one h
    lia
   rw[Finset.erase_eq_of_notMem h]
   lia
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (by lia:0<(L.erase z).card)
 have:=Finset.card_erase_add_one hx
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by lia:0<((L.erase z).erase x).card)
 obtain ⟨yx,hy⟩:=Finset.mem_erase.mp hy
 obtain ⟨yz,ly⟩:=Finset.mem_erase.mp hy
 obtain ⟨xz,lx⟩:=Finset.mem_erase.mp hx
 exact ⟨x,(Finset.mem_sdiff.mp lx).1,y,(Finset.mem_sdiff.mp ly).1,xz.symm,yz.symm,yx.symm,low x lx,low y ly⟩
theorem uAnB (hq:q=1\/q=2) (vn:v.V≠0) {x y:K} (ne:x≠y):
  v.u x y≠0/\(v.u x y).natDegree=v.V.natDegree:=by
 change gap (q:=q) x y*v.V≠0/\(gap (q:=q) x y*v.V).natDegree=_
 exact ⟨mul_ne_zero (gapn hq ne) vn,by rw[natDegree_mul (gapn hq ne) vn,gapd,zero_add]⟩
end
section
theorem uvy (D:ubN) (i:Fin 3):(Mi D i).natDegree+2*i.val*wY<= D.W_F:=by
  rw[Mi,ujX]
  have b:=D.ulA i
  have w:=D.hWF_lo
  have g:=i.isLt
  simp only[wY] at *
  lia
theorem xWQ {z:K} (hz:z∈S) (P Q:K[X]):
  j.h z*Q*P*p.form z P Q=Q*P*(f.a z*P^4+(f.H*f.b z)*P^2*Q^2+f.c z*Q^4):=by
 rw[j.ea _ hz,p.br _ hz,j.ec _ hz]
 unfold LinearJet.Pencil.form LinearJet.Pz
 ring
theorem uA9C (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1\/q=2)
  {z y:K} (h0:z=u.z\/z∈u.V) (hy:y∈u.V) (zy:z≠y)
  (hz:p.Good z) (rr:(p.r z).natDegree=(p.r y).natDegree)
  (hv:v.V≠0) (hh:(j.h z).natDegree<=(j.h y).natDegree)
  (h:safe v g z) {e:ℕ} (de:excess v z=e) (he:0< e):
  ((p.r y*v.t)^2*w.M1 z+(v.u z y)^2*w.M2 z).natDegree+2*wY+e<=
   g.WF+2*((p.r z).natDegree+v.t.natDegree):=by
 have cap₀(x:K)(hx:x∈S):(w.M0 x).natDegree<= g.WF:=by
  have d:=uvy (pin.d x hx).D 0
  rw[pin.m0 x hx]
  simpa only [Fin.val_zero,mul_zero,zero_mul,add_zero,(pin.d x hx).weight] using d
 have qn:=mul_ne_zero (u.good y hy).rn v.tn
 have qd:(p.r y*v.t).natDegree=(p.r z).natDegree+v.t.natDegree:=by
  rw[natDegree_mul (u.good y hy).rn v.tn,rr]
 obtain ⟨pn,d⟩:=uAnB hq hv zy
 have pd:(v.u z y).natDegree=(p.r z).natDegree+v.t.natDegree+wY+e:=by
  unfold excess at de
  lia
 have cm:=uAsk u h0 hy hz rr hh g.WF (cap₀ y (u.good y hy).mem)
 unfold LinearJet.Pencil.con at cm
 rw[xWQ hz.mem,<-rr] at cm
 obtain ⟨ad,bd⟩:=h
 have cd:=(degABC (pin.d z hz.mem).D).2.2
 have wf:=(pin.d z hz.mem).D.hWF_lo
 rw[<-pin.c,cost,(pin.d z hz.mem).weight] at cd
 rw[(pin.d z hz.mem).weight] at wf
 refine uBhN pn qn pd qd (cap₀ z hz.mem) (A:=f.a z) (B:=f.H*f.b z) (C:=f.c z) ?_ ?_ ?_ cm
 all_goals simp only[wY] at *;lia
end
end uez
end LinearJet.Pencil.Reduced
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube
section
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 210000
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" =>FractionRing F[X]
def uix (x:F) (a:E) (d:ℤ):Prop:=a≠0-> d<= ord x a
namespace uix
variable {x:F} {a b v:FractionRing F[X]} {m n:ℤ}
theorem mk {d:ℤ} (h:a=0\/d<= ord x a):uix x a d:=
 fun hn=>h.resolve_left hn
theorem ws (h:uix x a m):a=0\/m<= ord x a:=or_iff_not_imp_left.mpr h
theorem here (x:F) (a:E):uix x a (ord x a):=fun _=>le_rfl
theorem we (h:uix x a m) (l:n<= m):uix x a n:=fun hn=>l.trans (h hn)
theorem mul (ha:uix x a m) (hb:uix x b n):uix x (a*b) (m+n):=by
 intro hn
 obtain ⟨an,bn⟩:=mul_ne_zero_iff.mp hn
 rw[ord_mul x an bn]
 exact add_le_add (ha an) (hb bn)
theorem add (ha:uix x a m) (hb:uix x b n):uix x (a+b) (min m n):=
 fun hn=>uhn x hn ha.ws hb.ws
theorem pow (h:uix x a m) (i:ℕ) (z:i≠0:=by decide):uix x (a^i) (i*m):=by
 intro hn
 have an:a≠0:=by intro az;rw[az,zero_pow z] at hn;exact hn rfl
 rw[ord_pow x an]
 exact mul_le_mul_of_nonneg_left (h an) (by positivity)
theorem root (h:uix x a m) (e:rationalDerivative a=b^2):uix x b (m/2):=
 mk (u85 x e _ h.ws)
theorem quotient (h:uix x a m) (bn:b≠0):uix x (a/b) (m-ord x b):=by
 intro hn
 have an:a≠0:=by intro z;rw[z,zero_div] at hn;exact hn rfl
 rw[ord_div x an bn]
 have:=h an;omega
theorem numerator (h:uix x (a^2*v) n) (ha:uix x a m)
  {r:ℤ} (d:0<= r) (pr:0< r-> v≠0/\ord x v= -r) (ar:n<=2*m):
  uix x a ((r+n+1)/2):=by
 intro an
 rcases eq_or_lt_of_le d with z|p
 ·have:=ha an
  omega
 obtain ⟨vn,ov⟩:=pr p
 have e:=h (mul_ne_zero (pow_ne_zero _ an) vn)
 rw[ord_mul x (pow_ne_zero _ an) vn,ord_pow x an,ov] at e
 omega
end uix
end
section
open Polynomial
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" =>FractionRing F[X]
section
structure qhd (x:F) (a b c p q r:E) (d B m:ℤ):Prop where
 p0:uix x p (max (2*d+d%2) ((m+3*d+d%2+max (d%2) B+1)/2))
 q0:3*d+d%2<= ord x q
 r0:uix x r (max (d+d%2) ((m+d+d%2+max (d%2) B+1)/2))
 p1:uix x p ((ord x a+max (d%2) B)/2)
 q1:m+5*d+2*(d%2)<=2*ord x q
 r1:uix x r ((ord x b+max (d%2) B)/2)
theorem twr47 (x:F) {a b c p q r v m₂ m₁ m₀:E} (qn:q≠0)
  {d B m:ℤ} (dp:1<= d) (b0:0<= B) (b1:B<=1)
  (fa:4*d+d%2<= ord x a) (fb:2*d+d%2<= ord x b) (fc:uix x c (max (d%2) B))
  (f₂:uix x m₂ (3*d+d%2)) (f₁:uix x m₁ (d+d%2)) (f₀:uix x m₀ 0)
  (m0:0<= m) (mv:0< m-> v≠0/\ord x v= -m)
  (pd:rationalDerivative (a*c)=p^2) (qd:rationalDerivative (a*b)=q^2)
  (rd:rationalDerivative (b*c)=r^2)
  (pv:p^2*v=a*m₀+c*m₂) (qv:q^2*v=a*m₁+b*m₂) (rv:r^2*v=b*m₀+c*m₁):
  qhd x a b c p q r d B m:=by
 have oa:=uix.here x a
 have ob:=uix.here x b
 have ap:=(oa.mul fc).root pd
 have aq:=((oa.mul ob).root qd) qn
 have ar:=(ob.mul fc).root rd
 have ha:=oa.we fa
 have hb:=ob.we fb
 have ep:uix x (p^2*v) (3*d+d%2+max (d%2) B):=by
  rw[pv]
  exact ((ha.mul f₀).add (fc.mul f₂)).we (by omega)
 have eq:uix x (q^2*v) (5*d+2*(d%2)):=by
  rw[qv]
  exact ((ha.mul f₁).add (hb.mul f₂)).we (by omega)
 have er:uix x (r^2*v) (d+d%2+max (d%2) B):=by
  rw[rv]
  exact ((hb.mul f₀).add (fc.mul f₁)).we (by omega)
 have a0:uix x p (2*d+d%2):=ap.we (by omega)
 have q0:3*d+d%2<= ord x q:=by omega
 have b2:uix x r (d+d%2):=ar.we (by omega)
 have cp:=ep.numerator a0 m0 mv (by omega)
 have cq:=eq.numerator ((uix.here x q).we q0) m0 mv (by omega) qn
 have cr:=er.numerator b2 m0 mv (by omega)
 refine ⟨?_,q0,?_,ap,by omega,ar⟩
 ·intro hn
  have:=cp hn
  exact max_le (a0 hn) (by omega)
 ·intro hn
  have:=cr hn
  exact max_le (b2 hn) (by omega)
theorem qhd.det {x:F} {a b c p q r M k:E} {d B m:ℤ} (h:qhd x a b c p q r d B m)
  (qn:q≠0) (Mn:M≠0) (kn:k≠0) (eq:M^2*k=p^2+q*r) (b1:B<=1):
  4*d+2*(d%2)<= ord x k+2*ord x M/\m+3*d+d%2+B<= ord x k+2*ord x M/\
  min (ord x a-1+max (d%2) B) (ord x q+(ord x b+max (d%2) B)/2)<= ord x k+2*ord x M:=by
 have f (u:ℤ) (pc:p≠0-> u<=2*ord x p) (rc:r≠0-> u<= ord x q+ord x r):
   u<= ord x k+2*ord x M:=by
  have:=uAPx x qn Mn kn eq u
   (or_iff_not_imp_left.mpr pc) (or_iff_not_imp_left.mpr rc)
  omega
 have q0:=h.q0
 have q1:=h.q1
 refine ⟨f _ ?_ ?_,f _ ?_ ?_,f _ ?_ ?_⟩
 ·intro hn;have:=h.p0 hn;omega
 ·intro hn;have:=h.r0 hn;omega
 ·intro hn;have:=h.p0 hn;omega
 ·intro hn;have:=h.r0 hn;omega
 ·intro hn;have:=h.p1 hn;omega
 ·intro hn;have:=h.r1 hn;omega
end
section
theorem qhd.shift {x:F} {a b c p q r M v U:E} {d B m:ℤ} (h:qhd x a b c p q r d B m)
  (Mn:M≠0) (Un:U≠0) (eq:U=(r+q*v^2)/M^2)
  (vo:uix x v (-m)):
  -ord x U<= max (-d-d%2) (2*m-ord x q)+2*ord x M:=by
 have z:=((h.r0.add ((uix.here x q).mul (vo.pow 2))).quotient (pow_ne_zero 2 Mn))
 rw[<-eq,ord_pow x Mn] at z
 have:=z Un
 omega
private theorem uAVv (x:F) {a p q:E}
  (an:a≠0) (qn:q≠0) {v:ℤ}
  (pad:p=0\/v<= ord x p):
  rationalOdd (a*p/q)=0\/(ord x a+v-ord x q)/2<= ord x (rationalOdd (a*p/q)):=by
 apply uAo6
 by_cases pz:p=0
 ·exact Or.inl (by rw[pz,mul_zero,zero_div])
 rw[ord_div x (mul_ne_zero an pz) qn,ord_mul x an pz]
 exact Or.inr (by have h:=pad.resolve_left pz;omega)
private theorem uAVs (x:F) (u:E) (h:ℤ)
  (reg:rationalDerivative u=0\/2*h<= ord x (rationalDerivative u)):
  rationalOdd u=0\/h<= ord x (rationalOdd u):=by
 by_cases z:rationalOdd u=0
 ·exact Or.inl z
 have dn:rationalDerivative u≠0:=pow_ne_zero _ z
 have e:=reg.resolve_left dn
 change 2*h<= ord x ((rationalOdd u)^2) at e
 rw[ord_pow x z] at e
 change 2*h<=2*ord x (rationalOdd u) at e
 exact Or.inr (by omega)
theorem qhd.middle {x:F} {a b c p q r g R M gamma P v:E} {d B m:ℤ}
  (h:qhd x a b c p q r d B m)
  (bn:b≠0) (qn:q≠0) (Mn:M≠0) (gn:g≠0) (γn:gamma≠0)
  (Rn:R≠0) (pn:P≠0) (γ0:ord x gamma=0)
  (bEq:rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)
  (bD:uix x (rationalDerivative (b*v)) (d+d%2)):
  ord x g-ord x M-ord x R+min ((d+1)/2)
   ((ord x b+max (2*d) ((m+3*d+2*(d%2)+1)/2)-ord x q)/2)<= ord x P:=by
 let term:=gamma*M*R/g*P
 have termN:term≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn
 have left:=uAVs x (b*v) ((d+1)/2) (bD.we (by omega)).ws
 have right:=uAVv x bn qn (h.p0.we
  (show max (2*d) ((m+3*d+2*(d%2)+1)/2)<=_ from by omega)).ws
 have sum:term=rationalOdd (b*v)+rationalOdd (b*p/q):=by
  have bb:rationalOdd (b*v)=rationalOdd (b*p/q)+term:=bEq
  rw[bb,add_comm (rationalOdd (b*p/q)) term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:=uhn x (sum ▸ termN) left right
 rw[<-sum] at z
 unfold term at z
 rw[ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn) pn,
  ord_div x (mul_ne_zero (mul_ne_zero γn Mn) Rn) gn,
  ord_mul x (mul_ne_zero γn Mn) Rn,ord_mul x γn Mn,γ0,zero_add] at z
 omega
end
section
theorem uDhf (x:F) {a b c v M gamma Y₁ U H g R:E}
  (an:a≠0) (Mn:M≠0) (γn:gamma≠0) (γ0:ord x gamma=0) (yn:Y₁≠0)
  (Un:U≠0) (gn:g≠0)
  (slope:H=gamma^4*a*M^3*Y₁*U^4)
  (form:H=a*v^4+b*v^2+c) (re:R=g*U)
  {m k:ℤ} (vo:uix x v (-m)) (co:uix x c k):
  4*(ord x g-ord x R)<=ord x Y₁ +
   max (ord x a+3*ord x M-k)
    (max (4*m+3*ord x M) (2*m+ord x a+3*ord x M-ord x b)):=by
 have hn:H≠0:=slope.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un)
 have f:=(((uix.here x a).mul (vo.pow 4)).add
  ((uix.here x b).mul (vo.pow 2))).add co
 rw[<-form] at f
 have l:=f hn
 rw[slope,ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an)
  (pow_ne_zero 3 Mn)) yn) (pow_ne_zero 4 Un),
  ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn)) yn,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 γn) an) (pow_ne_zero 3 Mn),
  ord_mul x (pow_ne_zero 4 γn) an,ord_pow x γn,ord_pow x Mn,ord_pow x Un,γ0] at l
 rw[re,ord_mul x gn Un]
 omega
end
end
section
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>extend jK
open ubQ.ub2 ubQ.ub2.ubr ucP
open udk
attribute [local irreducible] Ndom
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
structure uh7 (D:ubN) (t:K[X]):Prop where
 tn:t≠0
 charges:t^3∣Mi D 2/\t∣Mi D 1/\∃A B:K[X],D.gj 2=t^4*A/\D.gj 1=t^2*B/\t∣t.derivative*A/\
  t∣t.derivative*B/\t∣t.derivative*D.gj 0
 clear:∀i,2<= D.k i-> t.eval (BinaryIRSProfile.domain i)≠0
namespace uh7
variable {t:K[X]} (f:uh7 D t)
theorem at_node {i:I} (hi:D.k i=1) {x:L} (xi:x=jK (BinaryIRSProfile.domain i))
  (d:0< ord x (ext (planeMap t))) (f:uh7 D t):
  uix x (ext (planeMap (D.gj 0))) 1:=by
 rw[xi,ucj,<-eq_rootMultiplicity_map (jK).injective] at d
 have tx:t.eval (BinaryIRSProfile.domain i)=0:=
  (rootMultiplicity_pos f.tn).mp (by omega)
 obtain ⟨_,_,a,b,ea,eb,_⟩:=f.charges
 have h:=uqS (D:=D) i
 rw[hi,show 2*1-1=1 by decide,pow_one,uuk,ea,eb] at h
 have e:=(dvd_iff_isRoot.mp h)
 simp only[IsRoot,eval_add,eval_mul,eval_pow,tx,zero_pow (by decide:(4:ℕ)≠0),
  zero_pow (by decide:(2:ℕ)≠0),zero_mul,zero_add] at e
 intro ne
 have nn:D.gj 0≠0:=by intro z;rw[z,map_zero,map_zero] at ne;exact ne rfl
 have one:=(rootMultiplicity_pos nn).mpr e
 rw[xi,ucj,<-eq_rootMultiplicity_map (jK).injective]
 omega
theorem jrQ {x:L} {kind:TerminalSiteKind} (site:TerminalSiteAt D x kind)
  (d:0< ord x (ext (planeMap t))) (f:uh7 D t):
  kind.isNode=kind.lowAllowance/\kind.threeCredit=0/\
  ∃ B:ℤ,0<= B/\B<= kind.lowAllowance/\(kind=.one-> B=1)/\
   uix x (ext (planeMap (D.gj 0))) B:=by
 have nh (i:I) (xi:x=jK (BinaryIRSProfile.domain i)) (hk:2<= D.k i):False:=by
  rw[xi,ucj,<-eq_rootMultiplicity_map (jK).injective] at d
  exact f.clear i hk ((rootMultiplicity_pos f.tn).mp (by omega))
 have c0:uix x (ext (planeMap (D.gj 0))) 0:=
  fun _=>by rw[ucj];positivity
 cases site with
 | high i xi hi _ =>exact (nh i xi hi.ge).elim
 | exception i xi ex =>exact (nh i xi ex.1.ge).elim
 | three i xi hi =>exact (nh i xi (by omega)).elim
 | one i xi hi =>exact ⟨rfl,rfl,1,by decide,by decide,fun _=>rfl,f.at_node hi xi d⟩
 | zero i xi hi =>exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
 | exterior h =>exact ⟨rfl,rfl,0,by decide,by decide,by simp,c0⟩
end uh7
end
namespace uh7
section
theorem nz {u:K[X]} (pn:u≠0):planeMap u≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr pn
theorem nzL {u:K[X]} (pn:u≠0):ext (planeMap u)≠0:=
 (_root_.map_ne_zero ext).mpr (nz pn)
theorem nL:ext (planeMap Ndom)≠0:=nzL (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem wrD (D:ubN) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative):
  rationalDerivative (ext (planeMap (D.gj i))*ext (planeMap (D.gj j)))=ext (planeMap z)^2:=by
 rw[<-map_mul,<-map_mul,uh8,ufU,
  <-e,map_pow,map_pow]
theorem wrV (s:ubh D) (i j:Fin 3) (z:K[X]) (e:z^2=(D.gj i*D.gj j).derivative):
  ext (planeMap z)^2*ext (planeValue s)=
   ext (planeMap (D.gj i))*ext (planeMap (Mi D j))+
   ext (planeMap (D.gj j))*ext (planeMap (Mi D i)):=by
 have h:=congrArg ext (uy7 s i j)
 rw[<-e] at h
 simpa only [Mi,map_add,map_mul,map_pow] using h
noncomputable def mpole (x:L) (v:EL):ℤ:=max 0 (-ord x v)
theorem mreg (x:L) (v:EL):uix x v (-mpole x v):=by
 intro vn
 unfold mpole
 omega
theorem mp (x:L) (v:EL) (pos:0< mpole x v):v≠0/\ord x v= -mpole x v:=by
 unfold mpole at pos ⊢
 refine ⟨?_,by omega⟩
 intro z
 rw[z,uli] at pos
 omega
theorem wr47 {t:K[X]} (f:uh7 D t) (s:ubh D) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (B:ℤ)
  (dp:0< ord x (ext (planeMap t))) (b0:0<= B) (b1:B<=1)
  (fb:uix x (ext (planeMap (D.gj 0))) B):
  let d:=ord x (ext (planeMap t))
  4*d+d%2<= ord x (ext (planeMap (D.gj 2)))/\
  2*d+d%2<= ord x (ext (planeMap (D.gj 1)))/\
  uix x (ext (planeMap (D.gj 0))) (max (d%2) B)/\
  uix x (rationalDerivative (ext (planeMap (D.gj 1))*ext (planeValue s))) (d+d%2)/\
  qhd x (ext (planeMap (D.gj 2))) (ext (planeMap (D.gj 1))) (ext (planeMap (D.gj 0)))
   (ext (planeMap p)) (ext (planeMap q)) (ext (planeMap r)) d B (mpole x (ext (planeValue s))):=by
 intro d
 obtain ⟨fa,fb',fc,fd,fe⟩:=FpB x f.tn D.ucc bn
  (uA8x D x 2) (uA8x D x 1) f.charges
 have mul {u:K[X]} {n:ℤ} (h:u=0\/n<= ord x (ext (planeMap u))):uix x (ext (planeMap u)) n:=by
  intro hn
  exact h.resolve_left (by intro z;rw[z,map_zero,map_zero] at hn;exact hn rfl)
 have f0:uix x (ext (planeMap (D.gj 0))) (max (d%2) B):=fun hn=>max_le (mul fc hn) (fb hn)
 refine ⟨fa,fb',f0,?_,?_⟩
 ·rw[<-map_mul,uh8,us8]
  exact mul fe
 ·exact twr47 x (nzL qn) dp b0 b1 fa fb' f0 (mul fd) (mul fe)
   (fun _=>by rw[ucj];positivity) (le_max_left _ _) (mp x _)
   (wrD D 2 0 p p2) (wrD D 2 1 q q2) (wrD D 1 0 r r2)
   (wrV s 2 0 p p2) (wrV s 2 1 q q2) (wrV s 1 0 r r2)
end
section
theorem price {t:K[X]} (f:uh7 D t) (data:A.TerminalData B r) (p0:s.P0≠0)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative) (x:L) (m:ℤ) (kind:TerminalSiteKind)
  (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
  ukf 0 (2*ord x (ext (planeMap t))) (ord x (ext (planeMap t))) kind (data.pointNumbers x m):=by
 let d:=ord x (ext (planeMap t))
 have dn:0<= d:=by unfold d;rw[ucj];positivity
 rcases eq_or_lt_of_le dn with dz|dp
 ·unfold d at dz
  rw[<-dz]
  exact .inl ⟨rfl,mul_zero 2,rfl⟩
 obtain ⟨low,three,l,l0,li,one,cl⟩:=f.jrQ site dp
 have l1:l<=1:=li.trans (by cases kind<;>decide)
 obtain ⟨aa,bb,cc,bd,h⟩:=f.wr47 s bn qn p2 q2 r2 x l dp l0 l1 cl
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let c:=ext (planeMap (D.gj 0))
 let q₀:=ext (planeMap q)
 let p₀:=ext (planeMap p)
 let r₀:=ext (planeMap r)
 let v:=ext (planeValue s)
 let k:=ext (udG p q r)
 let M:=ext (planeMap Ndom)
 let γ:=ext (planeMap (C A.gamma))
 let Y₁:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let U:=ext data.direction
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let n:=data.pointNumbers x m
 have Mn:M≠0:=nL
 have qn':q₀≠0:=nzL qn
 have kn:k≠0:=(_root_.map_ne_zero ext).mpr data.det_ne
 have kn':M^2*k=p₀^2+q₀*r₀:=by
  unfold k udG
  rw[map_div₀,map_add,map_pow,map_mul,map_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero _ Mn)
 have me:ord x M=kind.lowAllowance:=site.site_values.1.trans low
 obtain ⟨k0,km,ka⟩:=h.det qn' Mn kn kn' l1
 have ke:ord x k=2*n.determinantRoot:=pr.det_eq
 have γn:γ≠0:=nzL (C_ne_zero.mpr A.gamma_ne)
 have γz:ord x γ=0:=uiZ x _
 have un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne
 have gn:ext (planeMap (A.secondG B))≠0:=nzL data.secondG_ne
 have yn:Y₁≠0:=nzL (uic B.coprime).ne_zero
 have sl:H=γ^4*a*M^3*Y₁*U^4:=by
  simpa only [H,γ,a,M,Y₁,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have form:H=a*v^4+b*v^2+c:=by
  unfold H
  rw[(unF s).1]
  simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  rfl
 have re:ext R=ext (planeMap (A.secondG B))*U:=by simpa only [U,map_mul] using congrArg ext data.R_eq
 have sp:=uDhf x (nzL D.ucc) Mn γn γz yn un gn sl form re (mreg x v) cc
 have sh:=(ukT s p0 q r q2 r2)
 have us:=h.shift Mn ((_root_.map_ne_zero ext).mpr sh) (by
  simp only[ud5,M,v,map_div₀,map_add,map_mul,map_pow]) (mreg x v)
 have pn:A.P≠0:=by
  intro z
  have eq:=A.cross_eq B
  rw[z] at eq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz data.cross_ne)) eq.symm
 have gne:ext (planeMap A.G)≠0:=by
  have e:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  intro z
  apply qn'
  unfold q₀
  rw[e,map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
 have bd':rationalOdd (b*v)=rationalOdd (b*p₀/q₀)+γ*M*ext R/ext (planeMap A.G)*ext A.P:=by
  have bo:=congrArg ext (A.shifted_odd_plane_equations qn 0).2.1
  rw[mul_div_assoc b p₀ q₀]
  simpa only [b,v,p₀,q₀,γ,M,map_add,map_zero,mul_zero,add_zero,map_mul,map_div₀,<-uts] using bo
 have md:=h.middle (nzL bn) qn' Mn gne γn ((_root_.map_ne_zero ext).mpr data.R_ne)
  ((_root_.map_ne_zero ext).mpr pn) γz bd' bd
 have br:n.middle+kind.lowAllowance=ord x b:=by
  change ord x b-ord x M+kind.lowAllowance=_
  rw[me,sub_add_cancel]
 have ad:ord x a=n.leading:=rfl
 have qd:ord x q₀=n.wronskianOrder:=rfl
 change 4*d+d%2<= ord x a at aa
 change 2*d+d%2<= ord x b at bb
 change 4*d+2*(d%2)<= ord x k+2*ord x M at k0
 change _<= ord x k+2*ord x M at km ka
 have pt:uuB d kind n l (mpole x v):=by
  refine ⟨low,three,l0,li,one,dp,aa,?_,le_max_left _ _,h.q0,h.q1,?_,?_,?_,?_,?_,?_⟩
  ·rw[br];exact bb
  ·rw[ke,me] at k0;omega
  ·rw[ke,me] at km;exact km
  ·rw[ke,me] at ka;rw[br];exact ka
  ·change 4*(n.secondNumerator-n.firstDirection)<= n.finalSource+
    max (n.leading+3*ord x M-max (d%2) l) (max (4*mpole x v+3*ord x M)
     (2*mpole x v+n.leading+3*ord x M-ord x b)) at sp
   rw[me,<-br,show ∀z:ℤ,z+3*kind.lowAllowance-(n.middle+kind.lowAllowance)=
    z+2*kind.lowAllowance-n.middle from fun z=>by ring] at sp
   exact sp
  ·rw[me] at us;exact us
  ·rw[br]
   rw[me] at md;exact md
 exact .inr (.inr ⟨rfl,rfl,l,mpole x v,pt⟩)
end
end uh7
end GlobalBridge
end
end
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitGroupOfFourthMoveGlobal47
section UnitGroupOfFourthCloseCost47
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
namespace u9d
section
theorem xOS:Ndom≠0:=by
 intro hn
 have v:=ucP.udu
 rw[hn,natDegree_zero] at v
 omega
theorem inh (p:K[X]) (h:p≠0):planeMap p≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
noncomputable def zjU (q:K[X]):K[X]:=(Ndom*q).derivative
noncomputable def jM (a b q:K[X]):K[X]:=((a*b)*(Ndom*q)).derivative
noncomputable def hM (p q r:K[X]):K[X]:=p^2+q*r
theorem qk0 (A:NativeAlphaData s p q R T):
  planeMap (zjU q)=(planeMap A.G)^2*A.Q^2:=by
 have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 rw[zjU,<-ufU,map_mul,h,
  show planeMap Ndom*(A.layer.next*(planeMap A.G)^2)=
   (planeMap A.G)^2*(planeMap Ndom*A.layer.next) by ring,
  ugO,uhJ,zero_mul,zero_add]
 rfl
theorem FRi (A:NativeAlphaData s p q R T):
  planeMap (jM (D.gj 2) (D.gj 1) q)=(planeMap Ndom*A.layer.next*planeMap A.G)^2*A.P^2:=by
 have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 have ab:planeMap (D.gj 2*D.gj 1)=planeMap Ndom*udN D:=by
  unfold udN
  rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (inh _ xOS)]
 have fac:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 rw[jM,<-ufU,map_mul,ab.trans (congrArg (planeMap Ndom * ·) fac),(map_mul planeMap Ndom q).trans (congrArg (planeMap Ndom * ·) h),
  show planeMap Ndom*(A.layer.next^2*planeMap A.Y)*
   (planeMap Ndom*(A.layer.next*(planeMap A.G)^2))=
   (planeMap Ndom*A.layer.next*planeMap A.G)^2*(A.layer.next*planeMap A.Y) by ring,
  ugO,uhJ,zero_mul,zero_add]
 rfl
theorem hM_eq (data:A.TerminalData B r):
  planeMap (hM p q r)=(planeMap Ndom)^2*A.terminalK^2:=by
 have h:=data.det
 unfold udG at h
 rw[hM,map_add,map_mul,map_pow,(div_eq_iff (pow_ne_zero 2 (inh _ xOS))).mp h,mul_comm]
theorem Gne (A:NativeAlphaData s p q R T) (qn:q≠0):planeMap A.G≠0:=by
 have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
 intro z
 exact inh _ qn (by rw[h,z];ring)
theorem Pnne (data:A.TerminalData B r):A.P≠0:=by
 intro z
 have eq:=A.cross_eq B
 rw[z] at eq
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.cross_ne)) eq.symm
theorem Qnne (data:A.TerminalData B r):A.Q≠0:=by
 have e:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
 rw[e]
 exact mul_ne_zero B.next_ne (pow_ne_zero 2 (inh _ data.secondG_ne))
theorem zoC (data:A.TerminalData B r) (qn:q≠0):
  hM p q r≠0/\zjU q≠0/\jM (D.gj 2) (D.gj 1) q≠0:=by
 refine ⟨?_,?_,?_⟩
 ·intro hn
  have e:=hM_eq data
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (inh _ xOS)) (pow_ne_zero 2 data.root_ne) e.symm
 ·intro hn
  have e:=qk0 A
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2 (Gne A qn)) (pow_ne_zero 2 (Qnne data)) e.symm
 ·intro hn
  have e:=FRi A
  rw[hn,map_zero] at e
  exact mul_ne_zero (pow_ne_zero 2
   (mul_ne_zero (mul_ne_zero (inh _ xOS) A.layer.next_ne) (Gne A qn)))
   (pow_ne_zero 2 (Pnne data)) e.symm
end
section
noncomputable abbrev ordK (x:L) (p:K[X]):=ord x (ext (planeMap p))
noncomputable abbrev zEF (x:L) (p:E):=ord x (ext p)
theorem lift {a:E} (an:a≠0):ext a≠0:=(_root_.map_ne_zero ext).mpr an
theorem om (x:L) {a b:E} (an:a≠0) (bn:b≠0):
  zEF x (a*b)=zEF x a+zEF x b:=by
 unfold zEF
 rw[map_mul,ord_mul x (lift an) (lift bn)]
theorem opw (x:L) {a:E} (an:a≠0) (n:ℕ):
  zEF x (a^n)=(n:ℤ)*zEF x a:=by
 unfold zEF
 rw[map_pow,ord_pow x (lift an)]
theorem km (x:L) {a b:K[X]} (an:a≠0) (bn:b≠0):
  ordK x (a*b)=ordK x a+ordK x b:=by
 change zEF x _=_
 rw[map_mul,om x (inh _ an) (inh _ bn)]
theorem kpw (x:L) {a:K[X]} (an:a≠0) (n:ℕ):
  ordK x (a^n)=(n:ℤ)*ordK x a:=by
 change zEF x _=_
 rw[map_pow,opw x (inh _ an)]
structure qrE (D:ubN) (p q r:K[X]) (x:L) (d:ℤ):Prop where
 nm:ordK x Ndom=0
 b:ordK x (D.gj 1)=ordK x (D.gj 2)+2*d
 ql:ordK x q=ordK x (D.gj 2)+d
 hl:ordK x (hM p q r)=2*ordK x (D.gj 2)+4*d
 jl:ordK x (jM (D.gj 2) (D.gj 1) q)=3*(ordK x (D.gj 2)+d)
 wl:ordK x (zjU q)=ordK x (D.gj 2)+d
theorem qrE.raw (data:A.TerminalData B r) (qn:q≠0)
  {x:L} {d m:ℤ} (w:qrE D p q r x d)
  (pr:TerminalPointRows .exterior (data.pointNumbers x m)):
  MoveRaw47 d .exterior (data.pointNumbers x m):=by
 obtain ⟨nm,b,ql,hl,jl,wl⟩:=w
 have mg:=Gne A qn
 have nx:=A.layer.next_ne
 have mn:=inh _ xOS
 have cp:=Pnne data
 have cq:=Qnne data
 have nz:=inh _ data.secondG_ne
 have hn:=inh _ (zoC data qn).1
 have hD:zEF x (udG p q r)=2*ordK x (D.gj 2)+4*d:=by
  have e:udG p q r*(planeMap Ndom)^2=planeMap (hM p q r):=by
   rw[data.det,hM_eq data,mul_comm]
  have hn':udG p q r≠0:=by
   rw[data.det]
   exact pow_ne_zero _ data.root_ne
  have ee:=congrArg (zEF x) e
  rw[om x hn' (pow_ne_zero _ mn),opw x mn] at ee
  change zEF x (planeMap Ndom)=_ at nm
  change zEF x (planeMap (hM p q r))=_ at hl
  rw[hl,nm] at ee
  simpa using ee
 have e1:=congrArg (zEF x) (FRi A)
 rw[om x (pow_ne_zero _ (mul_ne_zero (mul_ne_zero mn nx) mg))
   (pow_ne_zero _ cp),opw x (mul_ne_zero (mul_ne_zero mn nx) mg),opw x cp,
  om x (mul_ne_zero mn nx) mg,om x mn nx] at e1
 have e2:=congrArg (zEF x) (qk0 A)
 rw[om x (pow_ne_zero _ mg) (pow_ne_zero _ cq),opw x mg,opw x cq] at e2
 have qq:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
 rw[qq,om x B.next_ne (pow_ne_zero _ nz),opw x nz] at e2
 have i1:=pr.first_factor
 have i2:=pr.first_source_simple
 have i3:=pr.second_factor
 have i4:=pr.second_source_simple
 have i5:=pr.wronskian
 change ordK x (D.gj 2)+(ordK x (D.gj 1)-ordK x Ndom)=2*zEF x A.layer.next+ordK x A.Y at i1
 change ordK x A.Y=0\/ordK x A.Y=1 at i2
 change zEF x A.layer.next=2*zEF x B.next+_ at i3
 change ordK x q=zEF x A.layer.next+2*zEF x (planeMap A.G) at i5
 change zEF x (planeMap Ndom)=_ at nm
 change zEF x (planeMap (jM (D.gj 2) (D.gj 1) q))=_ at jl
 change zEF x (planeMap (zjU q))=_ at wl
 rw[nm,jl] at e1
 rw[wl] at e2
 have nh:ordK x Ndom=0:=nm
 rw[nh] at i1
 refine ⟨rfl,rfl,?_,hD,ql,?_,?_⟩
 ·change ordK x (D.gj 1)-ordK x Ndom=_
  rw[nh,sub_zero];exact b
 ·change 2*zEF x A.P=ordK x (D.gj 2)+d
  omega
 ·change zEF x (planeMap (A.secondG B))=0
  omega
end
end u9d
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open ucl ucl.u9d
section
theorem uCXx (A G g U V P Q C D:K[X])
  (gn:g≠0) (gp:g*P=Q^2)
  (e:g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0):
  V^8*discr A (G*g*U^2) C=U^8*discr A (G*g*V^2) D:=by
 have pm:g*(A*G*P).derivative=P*(A*G*g).derivative:=by
  have d:=congrArg derivative gp
  rw[uc9,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have ec:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))= (A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have dc:=congrArg derivative ec
 rw[uc9,derivative_mul,uc9,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),ufG,
  zero_mul,zero_add,derivative_mul (f:=U^4),ufG,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),uc9,uc9,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
 have cd:=(mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
 have ed:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
   (G*g*U*V)^2*Q^2:=by
  rw[<-gp]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have dd:=congrArg derivative ed
 simp only[derivative_add,derivative_mul,uc9,ufG,
   zero_mul,mul_zero,zero_add,add_zero] at dd
 have dd':g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
   P^2*(A*G*g).derivative=0:=by
  simpa only [derivative_mul] using dd
 have ee:V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative:=by
  linear_combination cd-(U^4*(A*D).derivative+
   U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
 have norm (X₁ X₂:K[X]):
   discr A (G*g*X₁^2) X₂=(A*X₂).derivative^2+
    X₁^4*(A*G*g).derivative*(G*g*X₂).derivative:=by
  unfold discr
  rw[show A*(G*g*X₁^2)=A*G*g*X₁^2 by ring,
    show G*g*X₁^2*X₂=G*g*X₂*X₁^2 by ring,
    derivative_mul (f:=A*G*g),uc9,mul_zero,add_zero,
    derivative_mul (f:=G*g*X₂),uc9,mul_zero,add_zero]
  ring
 rw[norm,norm]
 have e2:=congrArg (fun t:K[X] =>t^2) ee
 change (_:K[X])^2=(_+_)^2 at e2
 rw[add_pow_char _ _ 2] at e2
 have p2:=congrArg (fun t:K[X] =>t^2) pm
 change (_:K[X])^2=_^2 at p2
 apply mul_left_cancel₀ (pow_ne_zero 2 gn)
 linear_combination g^2*e2+U^4*V^4*p2+U^4*V^4*(A*G*g).derivative*dd' -
  (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])
theorem uA9G (z:K) (hz:z∈S):
  discr (f.a z) (f.H*f.b z) (f.c z) =
   (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z):=by
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec _ hz]
  have rule (h u v:K[X]):(h*u*(h*v)).derivative=h^2*(u*v).derivative:=by
   rw[show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
    uc9,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[rule,rule,rule]
  ring
theorem uCXy (z y:K) (hz:z∈S) (hy:y∈S):
  (j.h z)^4*(p.r z)^8*discr (f.a y) (f.H*f.b y) (f.c y) =
   (j.h y)^4*(p.r y)^8*discr (f.a z) (f.H*f.b z) (f.c z):=by
 let c:=x q y+x q z
 have gp:p.g*(j.P*c^2)=(p.L*c)^2:=by rw[<-mul_assoc,p.lp,mul_pow]
 have e:p.g^2*p.r z^4*j.Pz y+p.g^2*p.r y^4*j.Pz z+j.A*(j.P*c^2)^2+
   f.H*p.g^2*p.r y^2*p.r z^2*(j.P*c^2)=0:=by
  unfold c
  rw[mul_pow,<-pow_mul]
  exact (by convert Reduced.xO7 (p:=p) y z using 1;ring)
 have f0:=uCXx _ _ _ _ _ _ _ _ _ p.gn gp e
 rw[p.uA9G _ hz,p.uA9G _ hy]
 linear_combination (j.h z)^4*(j.h y)^4*f0
theorem VGH (z:K) (hz:z∈S):
  f.a z*(f.H*f.b z)=p.xh z^2*(j.A*f.H*p.g):=by
 rw[j.ea _ hz,p.br z hz,xh]
 ring
end
section
theorem uA9F {A B C D:K[X]} (f0:(A*B).derivative=0)
  (an:A≠0) (e:A*C=B*D):A*C.derivative=B*D.derivative:=by
 apply mul_left_cancel₀ an
 have t:=congrArg derivative (show A^2*C=A*B*D by linear_combination A*e)
 rw[derivative_mul,uc9,zero_mul,zero_add,derivative_mul (f:=A*B),
  f0,zero_mul,zero_add] at t
 convert t using 1<;>ring
theorem uCX3 {z y:K} (hz:z∈S) (hy:y∈S) (m n:K[X])
  (m2:m^2=(f.a z*(f.H*f.b z)).derivative)
  (n2:n^2=(f.a y*(f.H*f.b y)).derivative):p.xh z*n=p.xh y*m:=by
 rw[p.VGH _ hz,derivative_mul,uc9,zero_mul,zero_add] at m2
 rw[p.VGH _ hy,derivative_mul,uc9,zero_mul,zero_add] at n2
 apply Twin.uAXW
 rw[mul_pow,mul_pow,m2,n2]
 ring
theorem uCX2 {z y:K} (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
  (e:p.xh z*n=p.xh y*m):p.xh z*zjU n=p.xh y*zjU m:=by
 apply uA9F flat zn
 linear_combination Ndom*e
theorem uCX1 {z y:K} (hz:z∈S) (hy:y∈S)
  (flat:p.d z y=0) (zn:p.xh z≠0) {m n:K[X]}
  (e:p.xh z*n=p.xh y*m):
  p.xh z^3*jM (f.a y) (f.H*f.b y) n=p.xh y^3*jM (f.a z) (f.H*f.b z) m:=by
 apply uA9F _ (pow_ne_zero _ zn)
 ·rw[p.VGH _ hz,p.VGH _ hy]
  linear_combination (p.xh z)^2*(p.xh y)^2*(j.A*f.H*p.g)*Ndom*e
 ·rw[<-mul_pow,derivative_pow]
  unfold Pencil.d at flat
  rw[flat,mul_zero]
end
section
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
theorem uAhm (x:L₀) {a:K[X]} (an:a≠0):
  0< ordK x a↔(a.map ι₀).eval x=0:=by
 unfold ordK
 rw[ucj,Int.natCast_pos,rootMultiplicity_pos
  ((Polynomial.map_ne_zero_iff (ι₀).injective).mpr an)]
 rfl
theorem zSh (x:L₀) (a:K[X]):0<= ordK x a:=by
 unfold ordK
 rw[ucj]
 positivity
theorem xeu {x:L₀} {a b:K[X]} (an:a≠0) (c:IsCoprime a b) (h:ordK x a≠0):
  ordK x b=0:=by
 have ha:=(uAhm x an).mp (lt_of_le_of_ne (zSh x a) (Ne.symm h))
 have hb:(b.map ι₀).eval x≠0:=by
  intro hz
  obtain ⟨u,v,e⟩:=c
  have hh:=congrArg (fun p:K[X]=>(p.map ι₀).eval x) e
  simp only[Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,ha,hz,
   mul_zero,add_zero,Polynomial.map_one,eval_one] at hh
  exact zero_ne_one hh
 have bn:b≠0:=by intro he;rw[he,Polynomial.map_zero,eval_zero] at hb;contradiction
 exact le_antisymm (not_lt.mp (mt (uAhm x bn).mp hb)) (zSh x b)
theorem FOB {x:L₀} {k:TerminalSiteKind} (h:TerminalSiteAt D x k)
  (n:ordK x Ndom=0):k=.exterior:=by
 have no (i:I) (e:x=ι₀ (BinaryIRSProfile.domain i)):False:=by
  have m:0< ordK x Ndom:=by
   rw[uAhm x xOS,e,eval_map,eval₂_at_apply,ujw,map_zero]
  omega
 cases h<;>first | rfl | exact False.elim (no _ (by assumption))
end
section
local notation "L₀" =>AlgebraicClosure K
def xi6 (f:ubr S q) (y:K):=discr (f.a y) (f.H*f.b y) (f.c y)
def xRD (f:ubr S q) (y:K) (m:K[X]):=jM (f.a y) (f.H*f.b y) m
def qEK (p:j.Pencil) (z:K) (m:K[X]):=Ndom*j.A*p.g*f.H*p.xh z*m*xi6 f z*zjU m*xRD f z m
structure wtV (z:K) (m:K[X]):Prop where
 good:p.Good z
 m2:m^2=(f.a z*(f.H*f.b z)).derivative
 mn:m≠0
 dn:xi6 f z≠0
 onz:zjU m≠0
 jnz:xRD f z m≠0
variable {p} {z y:K} {m n:K[X]}
theorem uAta {u v w:K[X]} {s:ubh D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w):
  xi6 f y=hM u v w ^2:=by
 unfold xi6 discr hM
 rw[b.a,b.b,b.c,<-h.p2,<-h.q2,<-h.r2,add_pow_char _ _ 2,mul_pow]
theorem zob {u v w:K[X]} {s:ubh D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
  (data:A.TerminalData B w) (g:p.Good y):p.wtV y v:=by
 obtain ⟨hn,on,jn⟩:=zoC data h.qn
 refine ⟨g,by rw[b.a,b.b,h.q2],h.qn,?_,on,?_⟩
 ·rw[uAta b h]
  exact pow_ne_zero _ hn
 ·rw[xRD,b.a,b.b]
  exact jn
theorem wtV.xhn (s:p.wtV z m):p.xh z≠0:=
 mul_ne_zero (j.hn z s.good.mem) s.good.rn
theorem wtV.wn (s:p.wtV z m):p.qEK z m≠0:=
 mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (mul_ne_zero (mul_ne_zero (mul_ne_zero xOS j.an) p.gn) f.hn) s.xhn) s.mn) s.dn)
  s.onz) s.jnz
theorem wtV.cap (s:p.wtV z m):(p.qEK z m).natDegree<=40000000:=by
 have ha:=f.ad z s.good.mem
 have hb:=f.bd z s.good.mem
 have hc:=f.cd z s.good.mem
 have hh:=f.hd
 have dh:=f.hu
 have da:=j.ad
 have dg:=p.gd
 have dn47 (a:K[X]):a.derivative.natDegree<= a.natDegree:=(natDegree_derivative_le _).trans (Nat.sub_le _ _)
 have dm:m.natDegree<=3000000:=by
  have d:=congrArg natDegree s.m2
  rw[natDegree_pow] at d
  have e:=natDegree_derivative_le (f.a z*(f.H*f.b z))
  have v:=natDegree_mul_le (p:=f.a z) (q:=f.H*f.b z)
  have w:=natDegree_mul_le (p:=f.H) (q:=f.b z)
  omega
 have s1:=p.xhd s.good
 have nd:=udu
 have mm (a b:K[X]):(a*b).natDegree<= a.natDegree+b.natDegree:=natDegree_mul_le
 have s2:=(dn47 (Ndom*m)).trans (mm Ndom m)
 have f1:=mm f.H (f.b z)
 have f2:=mm (f.a z) (f.H*f.b z)
 have s3:=(dn47 ((f.a z*(f.H*f.b z))*(Ndom*m))).trans
   ((mm _ _).trans (Nat.add_le_add (mm _ _) (mm _ _)))
 have d1:=(dn47 (f.a z*f.c z)).trans (mm _ _)
 have d2:=(dn47 (f.a z*(f.H*f.b z))).trans (mm _ _)
 have d3:=(dn47 (f.H*f.b z*f.c z)).trans (mm _ _)
 have d4:(xi6 f z).natDegree<=10000000:=by
  unfold xi6 discr
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·rw[natDegree_pow];omega
  ·exact (mm _ _).trans (by omega)
 unfold qEK
 have k:=mm Ndom j.A
 have k1:=mm (Ndom*j.A) p.g
 have k2:=mm (Ndom*j.A*p.g) f.H
 have k3:=mm (Ndom*j.A*p.g*f.H) (p.xh z)
 have k4:=mm (Ndom*j.A*p.g*f.H*p.xh z) m
 have k5:=mm (Ndom*j.A*p.g*f.H*p.xh z*m) (xi6 f z)
 have k6:=mm (Ndom*j.A*p.g*f.H*p.xh z*m*xi6 f z) (zjU m)
 apply (mm _ _).trans
 simp only[xRD,zjU,jM] at *
 omega
end
section
local notation "L₀" =>AlgebraicClosure K
variable {p} {z y:K} {m n:K[X]}
theorem wtV.uAh2 (s:p.wtV z m) (t:p.wtV y n)
  (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.qEK z m))
  (α:L₀) (h:ordK α (p.r y)≠0):
  ordK α Ndom=0/\
  ordK α (f.a y)=ordK α (j.h y)/\
  ordK α (f.H*f.b y)=ordK α (f.a y)+2*ordK α (p.r y)/\
  ordK α n=ordK α (f.a y)+ordK α (p.r y)/\
  ordK α (xi6 f y)=4*ordK α (f.a y)+8*ordK α (p.r y)/\
  ordK α (xRD f y n)=3*(ordK α (f.a y)+ordK α (p.r y))/\
  ordK α (zjU n)=ordK α (f.a y)+ordK α (p.r y):=by
 have cop {u:K[X]} (b:IsCoprime (p.r y) u):ordK α u=0:=xeu t.good.rn b h
 unfold qEK at c
 have cj:=cop c.of_mul_right_right
 have c1:=c.of_mul_right_left
 have co:=cop c1.of_mul_right_right
 have c2:=c1.of_mul_right_left
 have cd:=cop c2.of_mul_right_right
 have c3:=c2.of_mul_right_left
 have cm:=cop c3.of_mul_right_right
 have c4:=c3.of_mul_right_left
 have cx:=cop c4.of_mul_right_right
 have c5:=c4.of_mul_right_left
 have ch:=cop c5.of_mul_right_right
 have c6:=c5.of_mul_right_left
 have cg:=cop c6.of_mul_right_right
 have c7:=c6.of_mul_right_left
 have ca:=cop c7.of_mul_right_right
 have cn:=cop c7.of_mul_right_left
 have a:ordK α (f.a y)=ordK α (j.h y):=by
  rw[j.ea _ t.good.mem,km α (j.hn _ t.good.mem) j.an,ca,add_zero]
 have eq:=p.uCX3 s.good.mem t.good.mem m n s.m2 t.m2
 have ea:ordK α (p.xh y)=ordK α (f.a y)+ordK α (p.r y):=by
  rw[xh,km α (j.hn _ t.good.mem) t.good.rn,a]
 refine ⟨cn,a,?_,?_,?_,?_,?_⟩
 ·rw[p.br _ t.good.mem,a,km α f.hn
    (mul_ne_zero (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn)),
    km α (mul_ne_zero (j.hn _ t.good.mem) p.gn) (pow_ne_zero _ t.good.rn),
    km α (j.hn _ t.good.mem) p.gn,kpw α t.good.rn,ch,cg]
  norm_num
 ·have e:=congrArg (ordK α) eq
  rw[km α s.xhn t.mn,km α t.xhn s.mn,cx,ea,cm,zero_add,add_zero] at e
  exact e
 ·have e:=congrArg (ordK α) (p.uCXy z y s.good.mem t.good.mem)
  change ordK α (_*_*xi6 f y)=ordK α (_*_*xi6 f z) at e
  have zhn:=j.hn _ s.good.mem
  have yhn:=j.hn _ t.good.mem
  have zr:=s.good.rn
  have yr:=t.good.rn
  rw[km α (mul_ne_zero (pow_ne_zero _ zhn) (pow_ne_zero _ zr)) t.dn,
    km α (mul_ne_zero (pow_ne_zero _ yhn) (pow_ne_zero _ yr)) s.dn,
    km α (pow_ne_zero _ zhn) (pow_ne_zero _ zr),
    km α (pow_ne_zero _ yhn) (pow_ne_zero _ yr),
    kpw α zhn,kpw α yhn,kpw α zr,kpw α yr,cd] at e
  rw[xh,km α zhn zr] at cx
  have:=zSh α (j.h z)
  have:=zSh α (p.r z)
  omega
 ·have e:=congrArg (ordK α) (p.uCX1 s.good.mem t.good.mem flat s.xhn eq)
  change ordK α (_*xRD f y n)=ordK α (_*xRD f z m) at e
  rw[km α (pow_ne_zero _ s.xhn) t.jnz,km α (pow_ne_zero _ t.xhn) s.jnz,
   kpw α s.xhn,kpw α t.xhn,cx,ea,cj] at e
  simpa using e
 ·have e:=congrArg (ordK α) (p.uCX2 flat s.xhn eq)
  rw[km α s.xhn t.onz,km α t.xhn s.onz,cx,ea,co,zero_add,add_zero] at e
  exact e
end
section
local notation "L₀" =>AlgebraicClosure K
open ube
variable {p} {z y:K} {m n:K[X]}
theorem wtV.xwa {u v w:K[X]} {s:ubh D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
  (data:A.TerminalData B w) (g:p.Good y)
  (a:p.wtV z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.qEK z m))
  {α:L₀} (d:ordK α (p.r y)≠0):
  ordK α (D.gj 2)=ordK α (j.h y)/\qrE D u v w α (ordK α (p.r y)):=by
 obtain ⟨nm,hl,b1,q1,d1,j1,o1⟩:=a.uAh2 (zob b h data g) flat c α d
 rw[b.a] at hl q1 o1
 rw[b.a,b.b] at b1
 rw[xRD,b.a,b.b] at j1
 rw[uAta b h,kpw α (zoC data h.qn).1,b.a] at d1
 exact ⟨hl,nm,b1,q1,by omega,j1,o1⟩
theorem wtV.uDhF {u v w:K[X]} {s:ubh D} {wR:f.Rich} {R T:RatK}
  {A:NativeAlphaData s u v R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (b:Reduced.Equiv.Agree wR y s) (h:NativeInputs A w)
  (data:A.TerminalData B w) (g:p.Good y)
  (a:p.wtV z m) (flat:p.d z y=0) (c:IsCoprime (p.r y) (p.qEK z m))
  {T₀ U V:K[X]} (tn:T₀≠0) (cp:IsCoprime (p.r y) T₀)
  (hu:j.h y=U*V) (cv:IsCoprime (p.r y) V) (du:U∣p.r y^98000)
  (tp:∀ (x:L₀) (m:ℤ) (kind:TerminalSiteKind),TerminalSiteAt D x kind->
   TerminalPointRows kind (data.pointNumbers x m)-> ordK x T₀≠0->
   ukf 0 (2*ordK x T₀) (ordK x T₀) kind (data.pointNumbers x m)):
  um0 data (p.r y) (T₀^2*U) T₀:=by
 intro α k kind site pr
 change ukf (ordK α (p.r y)) (ordK α (T₀^2*U)) (ordK α T₀) _ _
 have un:U*V≠0:=hu ▸ j.hn y g.mem
 have uu:=left_ne_zero_of_mul un
 have vn:=right_ne_zero_of_mul un
 rw[km α (pow_ne_zero _ tn) uu,kpw α tn]
 by_cases e:ordK α (p.r y)=0
 ·have u0:ordK α U=0:=by
   obtain ⟨l,hl⟩:=du
   have nv:U*l≠0:=hl ▸ pow_ne_zero 98000 g.rn
   have ee:=congrArg (ordK α) hl
   rw[kpw α g.rn,km α uu (right_ne_zero_of_mul nv),e,mul_zero] at ee
   have:=zSh α U
   have:=zSh α l
   omega
  rw[e,u0,add_zero]
  by_cases et:ordK α T₀=0
  ·rw[et]
   exact .inl ⟨rfl,mul_zero 2,rfl⟩
  exact tp α k kind site pr et
 obtain ⟨hl,loc⟩:=a.xwa b h data g flat c e
 have x:=FOB site loc.nm
 subst kind
 have raw:=loc.raw data h.qn pr
 rw[hu,km α uu vn,xeu g.rn cv e,add_zero] at hl
 rw[xeu g.rn cp e,mul_zero,zero_add,<-hl]
 exact .inr (.inl ⟨rfl,rfl,raw⟩)
end
end Pencil
end LinearJet
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucP
namespace u9d
theorem xoC (h:NativeInputs A r) (data:A.TerminalData B r) (ix sl:ℕ)
  (ha:(D.gj 2).natDegree+4*ix+sl+5242874<= D.W_F)
  (hb:(D.gj 1).natDegree+2*ix+sl+2+5242874<=2097152+D.W_F):
  spatialDegree (udG p q r)+4*(ix:ℤ)+(sl:ℤ)+5<=2*((D.W_F:ℤ)-5242874):=by
 have en:=inh _ xOS
 have detn:=inh _ (zoC data h.qn).1
 have e:udG p q r=planeMap (hM p q r)/(planeMap Ndom)^2:=by
  simp only[udG,hM,map_add,map_pow,map_mul]
 rw[e,ufz detn (pow_ne_zero _ en),udA en,
  spatialDegree_algebraMap,spatialDegree_algebraMap,udu]
 have deg (a b c:K[X]) (e:c^2=(a*b).derivative):
   2*c.natDegree<= a.natDegree+b.natDegree-1:=by
  have d:=natDegree_derivative_le (a*b)
  rw[<-e,natDegree_pow] at d
  exact d.trans (Nat.sub_le_sub_right natDegree_mul_le _)
 have hc:=D.uh3 0
 change (D.gj 0).natDegree<=D.W_F+1-1048575 at hc
 have dp:=deg _ _ _ h.p2
 have dq:=deg _ _ _ h.q2
 have dr:=deg _ _ _ h.r2
 have bh:(hM p q r).natDegree <= max (2*p.natDegree) (q.natDegree+r.natDegree):=by
  refine (natDegree_add_le _ _).trans (max_le_max ?_ natDegree_mul_le)
  rw[natDegree_pow]
 push_cast
 omega
end u9d
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
open ucl ucl.u9d
local notation "L₀" =>AlgebraicClosure K
open ube
variable {p} {z y:K} {m n:K[X]}
theorem uAiY {s:ubh D} (h:uqd s):
  ∃ (u v w:K[X]) (R T:RatK) (A:NativeAlphaData s u v R T)
   (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
   NativeInputs A w/\
   1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317720000+1197*(D.n3:ℤ)/\
   1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=321267000+1145*(D.n3:ℤ)/\
   ¬ujH D/\A.secondPhi B=0/\
   StableGuard63 (terminalCoordinates A B w) ((uby.denominator (D.gj 2)).natDegree:ℚ)/\
   (wdA (terminalCoordinates A B w) ((uby.denominator (D.gj 2)).natDegree:ℚ)/\(((Fits60 (terminalCoordinates A B w) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B w)/\¬T60.uoJ A B w)\/T60.uoJ A B w))/\Nonempty (A.TerminalData B w):=by
 obtain ⟨u,v,w,R,T,A,B,input,On,gate,short39,tight42,bad,zero,extra65,fit65⟩:=h
 exact ⟨u,v,w,R,T,A,B,input,short39,tight42,bad,zero,extra65,fit65,
  A.u4y B input.p0 input.bn w input.p2 input.q2 input.r2
   input.Tn zero input.norm input.width⟩
theorem uCX4 {s:ubh D} {wR:f.Rich}
  (b:Reduced.Equiv.Agree wR z s) (h:uqd s) (g:p.Good z):
  ∃ m:K[X],p.wtV z m/\p.qEK z m≠0/\(p.qEK z m).natDegree<=40000000:=by
 obtain ⟨_,v,_,_,_,_,_,input,_,_,_,_,_,_,⟨data⟩⟩:=uAiY h
 have a:=zob b input data g
 exact ⟨v,a,a.wn,a.cap⟩
theorem u7o {T₀:K[X]} (f0:T₀^4∣D.gj 2):
  (denominator (D.gj 2)).natDegree+4*T₀.natDegree<=(D.gj 2).natDegree:=by
 have f1:T₀^4∣(D.gj 2).derivative:=by
  obtain ⟨q0,eq⟩:=f0
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:Twin.core47 (D.gj 2)≠0:=by
  intro ht
  have d:=qc3 (D.gj 2)
  rw[ht] at d
  exact D.ucc (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (Vb2 f0 f1) n
 have e:=Twin.unP _ D.ucc
 rw[natDegree_pow] at d
 omega
end Pencil
end LinearJet
end
end ubr
end
section
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
open ube
open ucD
open ubQ.ub2.ubr
noncomputable def uff (D:ubN) (P Q T:K[X]):Finset I:=
 Finset.univ.filter fun i=>T.eval (BinaryIRSProfile.domain i)≠0/\
  P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)
structure ugW (D:ubN) (V:Finset K) (P S:K-> K[X]) (R T U:K[X]) (ix loss:ℕ):Prop where
 rn:R≠0
 tn:T≠0
 un:U≠0
 ur:U∣R^98000
 rt:IsCoprime R T
 rc:IsCoprime R Ndom
 clear:∀ i:I,2<= D.k i-> T.eval (BinaryIRSProfile.domain i)≠0
 res:R^20*U^9∣D.ResY
 base:∀y∈V,S y≠0/\(S y).natDegree=R.natDegree/\
  IsCoprime (S y) Ndom/\IsCoprime (S y) (D.gj 2)/\IsCoprime (S y) T/\IsCoprime (S y) R
 deg:∀y∈V,(P y).natDegree<=1048575+R.natDegree+T.natDegree+ix
 graph:∀y∈V,liftC D (P y) (S y*T)=0/\weI D (P y) (S y*T)≠0/\
  ∃M:K[X],weI D (P y) (S y*T)=R^4*U*M/\IsCoprime M R
 many:∀y∈V,1479061<=(uff D (P y) (S y*T) T).card+loss
 pair:∀y∈V,∀z∈V,y≠z->
  P y*S z+P z*S y≠0/\R∣P y*S z+P z*S y
noncomputable def uhK (D:ubN) (ix:ℕ):=
 min ix (min (D.W_F-((D.gj 2).natDegree+4*ix+5242874))
  (2097152+D.W_F-((D.gj 1).natDegree+2*ix+2+5242874)))
structure qyc (D:ubN) (db dt du ix loss:ℕ):Prop where
 size:db+dt+du+ix+loss<=5000
 ha:(D.gj 2).natDegree+4*ix+5242874<= D.W_F
 hb:(D.gj 1).natDegree+2*ix+2+5242874<=2097152+D.W_F
 ok:330408028000000-1100000000*((D.W_F:ℤ)-5242874)-3050000000*(D.n0:ℤ)-1214000000*(D.n1:ℤ)+
  1329750000*(D.n3:ℤ)+13500000*(ucu.nativeExceptional D:ℤ)+
  7000000*((ucu.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
  8000000000*(db:ℤ)+10000000000*(dt:ℤ)+8400000000*(ix:ℤ)+1100000000*((uhK D ix:ℤ)+(du:ℤ))+
  8100000000*(loss:ℤ)<=5050000000000
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthCloseCost47
end
