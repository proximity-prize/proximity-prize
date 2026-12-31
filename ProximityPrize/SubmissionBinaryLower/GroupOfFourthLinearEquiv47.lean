import ProximityPrize.SubmissionBinaryLower.LinScale60
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthLinearEquiv47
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace LinearJet
variable {f}(j:f.LinearJet)
def uxH(z:K):=(j.A.natDegree+(j.h z).natDegree+f.low51+1-290000)/2
theorem u5R(z:K)(h:j.A.natDegree+(j.h z).natDegree+f.low51<=380289):
 j.uxH z<=45145/\j.A.natDegree+(j.h z).natDegree+f.low51<=290000+2*j.uxH z /\
 (j.uxH z=0\/2*j.uxH z+289999<=j.A.natDegree+(j.h z).natDegree+f.low51):=by
 unfold uxH
 omega
namespace Pencil
variable {j}(p:j.Pencil)
section
def hcap(z:K):=min (min 285584 (210051-2*(p.r z).natDegree)) ((8388876+72*f.low51)/100)
theorem cap1(z:K):p.hcap z<=285584:=(min_le_left _ _).trans (min_le_left _ _)
theorem cap2{z:K}(hz:p.Good z):p.hcap z+2*(p.r z).natDegree<=210051:=by
 have:=hz.rg
 unfold hcap
 omega
theorem cap3(z:K):100*p.hcap z<=8388876+72*f.low51:=by unfold hcap;omega
theorem cap{z y:K}(s:p.Strip z y)(hz:p.Good z):
  (s.u z).natDegree<=p.hcap z/\(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
 have n:=j.hn z hz.mem
 rw[s.ez] at n
 have a:(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
  rw[s.ez,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=hz.hw
 have:=hz.usJ
 have:=uvx (f:=f)
 have:=s.rz
 have:=s.nz
 unfold hcap
 omega
theorem cap_y{z y:K}(s:p.Strip z y)(hy:p.Good y)(same:(p.r z).natDegree=(p.r y).natDegree):
  (s.u y).natDegree<=p.hcap z/\(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
 have n:=j.hn y hy.mem
 rw[s.ey] at n
 have a:(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
  rw[s.ey,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=hy.hw
 have:=hy.usJ
 have:=uvx (f:=f)
 have:=s.ry
 have:=s.ny
 unfold hcap
 omega
theorem a_upper{z:K}(hz:p.Good z):
  j.A.natDegree+(j.h z).natDegree+f.low51<=380289:=by
 have e:=hz.aa51
 rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an,add_comm] at e
 omega
theorem a_lower(wide:f.Wider){z:K}(hz:p.Good z):
  163944<=j.A.natDegree+(j.h z).natDegree:=by
 have d:=Twin.unP _ (f.an z hz.mem)
 rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
 have e:=wide z hz.mem
 rw[j.ea _ hz.mem] at e
 omega
theorem c_upper{z:K}(hz:p.Good z):
  (j.Pz z).natDegree+(j.h z).natDegree+f.low51<=4574589:=by
 by_cases n:j.Pz z=0
 ·rw[n,natDegree_zero]
  have:=hz.hw
  have:=uvx (f:=f)
  omega
 have e:=hz.cc51
 rw[show f.c z=j.h z*j.Pz z from j.ec _ hz.mem,
   natDegree_mul (j.hn z hz.mem) n,add_comm] at e
 omega
theorem uAaC{z y:K}(hz:p.Good z)(hy:p.Good y):
  (j.Pz z).natDegree+(j.h z).natDegree+2*f.low51+(pi (f:=f) y).natDegree<=4622955 /\
   ((pi (f:=f) y).natDegree+f.low51<=94000->(j.Pz z).natDegree+(j.h z).natDegree+2*f.low51+(pi (f:=f) y).natDegree<=4607512):=by
 by_cases n:j.Pz z=0
 ·rw[n,natDegree_zero]
  have hi:=hz.hw
  have lo:=uvx (f:=f)
  have pc:=Twin.unP _ (f.an y hy.mem)
  have aa:=hy.aa51
  unfold pi
  omega
 have e:=hy.cc70 z hz.mem
 rw[show f.c z=j.h z*j.Pz z from j.ec _ hz.mem,
   natDegree_mul (j.hn z hz.mem) n,add_comm] at e
 unfold pi;constructor<;>omega
open Twin
namespace Reduced
variable {p}(v:p.Reduced)
theorem uAhg(wide:f.Wider){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(ord:(j.h z).natDegree<=(j.h y).natDegree):
  2*(v.u z y).natDegree+(pi (f:=f) z).natDegree+f.low51+j.uxH z<=2*v.t.natDegree+2*(p.r z).natDegree+2225827 /\
  ((pi (f:=f) z).natDegree+f.low51<=94000 ->
    2*(v.u z y).natDegree+(pi (f:=f) z).natDegree+f.low51+j.uxH z<=
      2*v.t.natDegree+2*(p.r z).natDegree+2215846) /\
  ((pi (f:=f) z).natDegree+f.low51<=94000->195800<=(denominator (f.a z)).natDegree ->
    2*(v.u z y).natDegree+(pi (f:=f) z).natDegree+f.low51+j.uxH z<=
      2*v.t.natDegree+2*(p.r z).natDegree+2212480):=by
 have:=p.pi_short wide hz
 have cl (y:K)(hy:p.Good y):(j.Pz y).natDegree+(j.h y).natDegree+f.low51<=4312994+(denominator (f.a z)).natDegree:=by
  by_cases n:j.Pz y=0
  ·rw[n,natDegree_zero]
   have:=hy.hw
   have:=uvx (f:=f)
   omega
  have e:=hz.cc75 y hy.mem
  rw[show f.c y=j.h y*j.Pz y from j.ec _ hy.mem,natDegree_mul (j.hn y hy.mem) n] at e
  omega
 have clz:=cl z hz
 have cly:=cl y hy
 have ceq:=Twin.unP _ (f.an z hz.mem)
 have cp:(pi (f:=f) z).natDegree+(denominator (f.a z)).natDegree=(j.h z).natDegree+j.A.natDegree:=by
  unfold pi
  rw[add_comm,ceq,j.ea _ hz.mem,natDegree_mul (j.hn _ hz.mem) j.an]
 have ps:=p.pi_short wide hz
 have s66:=j.u5R z (p.a_upper hz)
 have π:(pi (f:=f) z).natDegree+163944<=j.A.natDegree+(j.h z).natDegree:=by
  have d:=Twin.unP _ (f.an z hz.mem)
  have b:=wide z hz.mem
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
  rw[j.ea _ hz.mem] at b
  unfold pi
  rw[j.ea _ hz.mem]
  omega
 have bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+(pi (f:=f) z).natDegree+j.uxH z<=
   128675+j.A.natDegree+(j.h z).natDegree /\
   ((pi (f:=f) z).natDegree+f.low51<=94000 ->
    (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+(pi (f:=f) z).natDegree+j.uxH z<=
     118694+j.A.natDegree+(j.h z).natDegree) /\
   ((pi (f:=f) z).natDegree+f.low51<=94000->195800<=(denominator (f.a z)).natDegree ->
    (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+(pi (f:=f) z).natDegree+j.uxH z<=
     115328+j.A.natDegree+(j.h z).natDegree):=by
  have d:=Twin.unP _ (f.an z hz.mem)
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
  have b:=wide z hz.mem
  have extra:=hz.bg75
  rw[j.ea _ hz.mem] at extra
  have r:=hz.bg53
  have cut72:=hz.bg72
  have sp:=j.u5R z (p.a_upper hz)
  have ps69:=p.pi_short wide hz
  rw[j.ea _ hz.mem] at b r cut72
  unfold pi at ps69 ⊢
  rw[j.ea _ hz.mem] at ps69 ⊢
  refine⟨?_,?_,?_⟩<;>omega
 by_cases n:v.u z y=0
 ·rw[n,natDegree_zero];refine⟨?_,?_,?_⟩<;>omega
 have d:j.A*(v.u z y)^4 =
   p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
   f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2:=by
  have e:=v.pol z y
  rw[add_right_comm] at e
  exact(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
 have a:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
   (p:=p.r y^4) (q:=v.t^4)) (le_refl (j.Pz z).natDegree))
 have b:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
   (p:=p.r z^4) (q:=v.t^4)) (le_refl (j.Pz y).natDegree))
 have c:=natDegree_mul_le.trans (Nat.add_le_add
  (natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=p.g))
     (le_refl (p.r z^2).natDegree))) (le_refl (p.r y^2).natDegree)))
     (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^2).natDegree))
 have g:=(natDegree_add_le _ _).trans
  (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)
 rw[<-d,natDegree_mul j.an (pow_ne_zero _ n)] at g
 simp only[natDegree_pow] at g
 have t:=uvx (f:=f)
 have cb (y:K)(hy:p.Good y):(j.Pz y).natDegree+(j.h y).natDegree+2*((pi (f:=f) z).natDegree+f.low51+j.uxH z)
     <=4451654+(j.h z).natDegree+j.A.natDegree /\
    ((pi (f:=f) z).natDegree+f.low51<=94000->(j.Pz y).natDegree+(j.h y).natDegree+2*((pi (f:=f) z).natDegree+f.low51+j.uxH z)
     <=4424960+(j.h z).natDegree+j.A.natDegree):=by
  have cx:=p.uAaC hy hz
  have cy:=cl y hy
  clear*-cx cy cp s66 ps
  constructor<;>omega
 have c1:=cb z hz
 have c2:=cb y hy
 clear*-c1 c2 bg g t same ord
 refine⟨?_,?_,?_⟩
 ·have k:=bg.1
  have v1:=c1.1
  have v2:=c2.1
  clear bg c1 c2
  omega
 ·intro h
  have k:=bg.2.1 h
  have v1:=c1.2 h
  have v2:=c2.2 h
  clear bg c1 c2
  omega
 ·intro h h'
  have k:=bg.2.2 h h'
  have v1:=c1.2 h
  have v2:=c2.2 h
  clear bg c1 c2
  omega
end Reduced
end
section
open Twin
namespace Reduced
variable {p}(v:p.Reduced)
theorem pcd(z y:K):(v.pc z y).natDegree<=(j.h y).natDegree+(p.r z).natDegree+
   v.t.natDegree+(v.u z y).natDegree:=
 natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add natDegree_mul_le (le_refl _))) (le_refl _))
theorem degC(w:f.Rich)(wide:f.Wider){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(ord:(j.h z).natDegree<=(j.h y).natDegree)(s:p.Strip z y):
  (v.nA w z y s).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5860555+p.hcap z+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree /\
  (94000<(pi (f:=f) z).natDegree+f.low51->(v.nA w z y s).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5842300+p.hcap z+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree) /\
  (195800<=(denominator (f.a z)).natDegree->(v.nA w z y s).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5854000+p.hcap z+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree) /\
  ((v.nA w z y s).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5854000+p.hcap z+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree\/(v.nA w z y s).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5860555+(s.u z).natDegree+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree):=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^6)) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (p.r y^4).natDegree))) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^4)) (le_refl (v.t^4).natDegree))) (le_refl (v.u z y^2).natDegree))) (le_refl (w.M1 y).natDegree)))
 have d:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^2)) (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^4).natDegree))) (le_refl (w.M2 y).natDegree)))
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r y^4)) (le_refl (v.t^4).natDegree))) (natDegree_derivative_le (v.pc z y*j.Pz z))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)) d)) e))
 have pc0:=(natDegree_mul_le (p:=v.pc z y) (q:=j.Pz z))
 have aa0:=(p.uAaC hz hz).1
 obtain⟨az,_,_⟩:=w.tight54 z hz.mem
 obtain⟨ay,by1,cy⟩:=w.tight54 y hy.mem
 change (w.M0 z).natDegree+f.low51<=5623163 at az
 change (w.M0 y).natDegree+f.low51<=5623163 at ay
 change (w.M1 y).natDegree+f.low51<=3526013 at by1
 change (w.M2 y).natDegree+f.low51<=1428863 at cy
 have sc:(pi (f:=f) z).natDegree+f.low51+j.uxH z<=128675:=by
  have e:=Twin.unP _ (f.an z hz.mem)
  have s:=j.u5R z (p.a_upper hz)
  have d:=hz.aa71
  have q:=p.pi_short wide hz
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi at q ⊢
  rw[j.ea _ hz.mem] at q ⊢
  omega
 have savedCore72:((pi (f:=f) z).natDegree+f.low51<=94000 /\
      (pi (f:=f) z).natDegree+f.low51+j.uxH z<=108606) \/
     (94000 < (pi (f:=f) z).natDegree+f.low51/\(w.M0 z).natDegree+f.low51<=5584945/\(w.M0 y).natDegree+f.low51<=5584945 /\
      (w.M1 y).natDegree+f.low51<=3487795/\(w.M2 y).natDegree+f.low51<=1390645):=by
  by_cases big:94000 < (pi (f:=f) z).natDegree+f.low51
  ·have ee:=Twin.unP _ (f.an z hz.mem)
   unfold pi low51 at big
   have m:=w.lowCore72 z hz.mem (by clear*-big ee;omega)
   exact Or.inr ⟨big,(m z hz.mem).1,m y hy.mem⟩
  left
  refine⟨le_of_not_gt big,?_⟩
  have e:=Twin.unP _ (f.an z hz.mem)
  have s:=j.u5R z (p.a_upper hz)
  have d:=hz.aa71
  have q:=le_of_not_gt big
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi at q ⊢
  rw[j.ea _ hz.mem] at q ⊢
  omega
 have pay:=v.uAhg wide hz hy same ord
 have cz:=p.cap s hz
 have cy0:=p.cap_y s hy same
 have sz:(p.smxh s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have sy:(p.smxh s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have pc:=v.pcd z y
 have span:j.uxH z<=45145:=(j.u5R z (p.a_upper hz)).1
 have span2:94000 < (pi (f:=f) z).natDegree+f.low51->j.uxH z<=16000:=by
  intro h
  have e:=Twin.unP _ (f.an z hz.mem)
  have s:=j.u5R z (p.a_upper hz)
  have d:=hz.aa71
  clear*-e s d h hz
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi at h
  rw[j.ea _ hz.mem] at h
  omega
 simp only[natDegree_pow] at w0
 have top (N:ℕ)
     (base:(w.M0 z).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z+p.hcap z+(s.u z).natDegree<=N)
     (baseY:(w.M0 y).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z+2*(s.u z).natDegree<=N)
     (one:(w.M1 y).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z+2*(s.u z).natDegree+2*(v.u z y).natDegree<=N+2*(p.r z).natDegree+2*v.t.natDegree)
     (two:(w.M2 y).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z+2*(s.u z).natDegree+4*(v.u z y).natDegree<=N+4*(p.r z).natDegree+4*v.t.natDegree)
     (der:(j.Pz z).natDegree+(j.h z).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z+p.hcap z+(s.u z).natDegree+(v.u z y).natDegree<=N+(p.r z).natDegree+v.t.natDegree):
     (v.nA w z y s).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=N+6*(p.r z).natDegree+6*v.t.natDegree:=by
  apply(Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right w0 _) _) _).trans
  clear*-base baseY one two der same cz cy0 sz sy pc pc0
  simp only[<- max_add_add_right,max_le_iff]
  exact⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,by omega⟩
 have cost:=cz.1
 clear*-top span span2 aa0 az ay by1 cy sc pay savedCore72 cost
 rcases savedCore72 with cut|save
 ·have good:=pay.2.1 cut.1
  have fine:=pay.2.2 cut.1
  clear pay span2
  refine⟨?_,by omega,?_,?_⟩
  ·apply top<;>omega
  ·intro d
   have fg:=fine d
   apply top<;>omega
  ·by_cases g:p.hcap z<=(s.u z).natDegree+6555
   ·right
    apply top<;>omega
   left
   apply top<;>omega
 have strong:=span2 save.1
 have good:=pay.1
 clear pay span2
 have l:=top (5842300+p.hcap z+(s.u z).natDegree) (by omega) (by omega) (by omega) (by omega) (by omega)
 clear*-l
 exact⟨by omega,fun _=>l,by omega,Or.inl (by omega)⟩
theorem degE(w:f.Rich)(wide:f.Wider){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(ord:(j.h z).natDegree<=(j.h y).natDegree)(s:p.Strip z y):
  2*(v.nE w z y s).natDegree+3*f.low51+(pi (f:=f) z).natDegree<=2951726+2*p.hcap z+2*(s.u z).natDegree+
   4*(p.r z).natDegree+4*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
 have saved69:=j.u5R z (p.a_upper hz)
 have:=p.a_upper hz
 have d0:(w.M2 z).natDegree+f.low51<=1428863:=(w.tight54 z hz.mem).2.2
 have d1:(w.M2 y).natDegree+f.low51<=1428863:=(w.tight54 y hy.mem).2.2
 have savedCore72:(pi (f:=f) z).natDegree+f.low51<=94000 \/
      ((w.M2 z).natDegree+f.low51<=1390645/\(w.M2 y).natDegree+f.low51<=1390645):=by
  by_cases big:94000 < (pi (f:=f) z).natDegree+f.low51
  ·have ee:=Twin.unP _ (f.an z hz.mem)
   unfold pi low51 at big
   have m:=w.lowCore72 z hz.mem (by clear*-big ee;omega)
   exact Or.inr ⟨(m z hz.mem).2.2,(m y hy.mem).2.2⟩
  exact Or.inl (le_of_not_gt big)
 have:=v.uAhg wide hz hy same ord
 have:=p.pi_short wide hz
 have:=p.cap s hz
 have:=p.cap_y s hy same
 have:(p.smxh s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.smxh s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=uvx (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 unfold nE
 omega
theorem degD(w:f.Rich)(wide:f.Wider){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(ord:(j.h z).natDegree<=(j.h y).natDegree)(s:p.Strip z y):
  2*(v.nD w z y s).natDegree+3*f.low51+(pi (f:=f) z).natDegree<=2951726+2*p.hcap z+2*(s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree:=by
 have d:=v.degE w wide hz hy same ord s
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=v.t^4) (q:=p.r y^4)) (le_refl (v.nE w z y s).natDegree)))
 rw[natDegree_pow,natDegree_pow] at e
 unfold nD
 omega
theorem degE79(w:f.Rich)(wide:f.Wider){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(ord:(j.h z).natDegree<=(j.h y).natDegree)(s:p.Strip z y):
  2*(v.nE w z y s).natDegree+4*f.low51+2*(pi (f:=f) z).natDegree<=3045726+2*p.hcap z+2*(s.u z).natDegree+
   4*(p.r z).natDegree+4*v.t.natDegree /\
  (94000<(pi (f:=f) z).natDegree+f.low51->2*(v.nE w z y s).natDegree+4*f.low51+2*(pi (f:=f) z).natDegree<=3018678+2*p.hcap z+2*(s.u z).natDegree+
   4*(p.r z).natDegree+4*v.t.natDegree):=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
 have saved69:=j.u5R z (p.a_upper hz)
 have:=p.a_upper hz
 have d0:(w.M2 z).natDegree+f.low51<=1428863:=(w.tight54 z hz.mem).2.2
 have d1:(w.M2 y).natDegree+f.low51<=1428863:=(w.tight54 y hy.mem).2.2
 have saveA72:(pi (f:=f) z).natDegree+f.low51<=94000 \/
     j.A.natDegree+(j.h z).natDegree+f.low51<=320000:=by
  have e:=Twin.unP _ (f.an z hz.mem)
  have d:=hz.aa71
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi
  rw[j.ea _ hz.mem]
  omega
 have savedCore72:(pi (f:=f) z).natDegree+f.low51<=94000 \/
      ((w.M2 z).natDegree+f.low51<=1390645/\(w.M2 y).natDegree+f.low51<=1390645):=by
  by_cases big:94000 < (pi (f:=f) z).natDegree+f.low51
  ·have ee:=Twin.unP _ (f.an z hz.mem)
   unfold pi low51 at big
   have m:=w.lowCore72 z hz.mem (by clear*-big ee;omega)
   exact Or.inr ⟨(m z hz.mem).2.2,(m y hy.mem).2.2⟩
  exact Or.inl (le_of_not_gt big)
 have:=v.uAhg wide hz hy same ord
 have:=p.pi_short wide hz
 have:=p.cap s hz
 have:=p.cap_y s hy same
 have:(p.smxh s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.smxh s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=uvx (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 unfold nE
 constructor<;>omega
theorem degD79(w:f.Rich)(wide:f.Wider){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(ord:(j.h z).natDegree<=(j.h y).natDegree)(s:p.Strip z y):
  2*(v.nD w z y s).natDegree+4*f.low51+2*(pi (f:=f) z).natDegree<=3045726+2*p.hcap z+2*(s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree /\
  (94000<(pi (f:=f) z).natDegree+f.low51->2*(v.nD w z y s).natDegree+4*f.low51+2*(pi (f:=f) z).natDegree<=3018678+2*p.hcap z+2*(s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree):=by
 have d:=v.degE79 w wide hz hy same ord s
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=v.t^4) (q:=p.r y^4)) (le_refl (v.nE w z y s).natDegree)))
 rw[natDegree_pow,natDegree_pow] at e
 unfold nD
 constructor<;>omega
theorem degE2(w:f.Rich)(wide:f.Wider){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(ord:(j.h z).natDegree<=(j.h y).natDegree)(s:p.Strip z y):
  (v.nE w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.low51<=1628034+p.hcap z+(s.u z).natDegree+
   2*(p.r z).natDegree+2*v.t.natDegree /\
  ((pi (f:=f) z).natDegree+f.low51<=94000->(v.nE w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.low51<=1616863+p.hcap z+(s.u z).natDegree+
   2*(p.r z).natDegree+2*v.t.natDegree):=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
 have saved69:=j.u5R z (p.a_upper hz)
 have:=p.a_upper hz
 have d0:(w.M2 z).natDegree+f.low51<=1428863:=(w.tight54 z hz.mem).2.2
 have d1:(w.M2 y).natDegree+f.low51<=1428863:=(w.tight54 y hy.mem).2.2
 have saveA72:(pi (f:=f) z).natDegree+f.low51<=99500 \/
     j.A.natDegree+(j.h z).natDegree+f.low51<=316360:=by
  have e:=Twin.unP _ (f.an z hz.mem)
  have d:=hz.aa71
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi
  rw[j.ea _ hz.mem]
  omega
 have savedCore72:(pi (f:=f) z).natDegree+f.low51<=94000 \/
      ((w.M2 z).natDegree+f.low51<=1390645/\(w.M2 y).natDegree+f.low51<=1390645):=by
  by_cases big:94000 < (pi (f:=f) z).natDegree+f.low51
  ·have ee:=Twin.unP _ (f.an z hz.mem)
   unfold pi low51 at big
   have m:=w.lowCore72 z hz.mem (by clear*-big ee;omega)
   exact Or.inr ⟨(m z hz.mem).2.2,(m y hy.mem).2.2⟩
  exact Or.inl (le_of_not_gt big)
 have:=v.uAhg wide hz hy same ord
 have:=p.pi_short wide hz
 have:=p.cap s hz
 have:=p.cap_y s hy same
 have:(p.smxh s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.smxh s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=uvx (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 unfold nE
 constructor<;>omega
theorem degD2(w:f.Rich)(wide:f.Wider){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(ord:(j.h z).natDegree<=(j.h y).natDegree)(s:p.Strip z y):
  (v.nD w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.low51<=1628034+p.hcap z+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree /\
  ((pi (f:=f) z).natDegree+f.low51<=94000->(v.nD w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.low51<=1616863+p.hcap z+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree):=by
 have d:=v.degE2 w wide hz hy same ord s
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=v.t^4) (q:=p.r y^4)) (le_refl (v.nE w z y s).natDegree)))
 rw[natDegree_pow,natDegree_pow] at e
 unfold nD
 constructor<;>omega
end Reduced
end
section
def regular(z:K):=p.r z∣j.h z*(p.r z).derivative
theorem regular_of(z y:K)(flat:p.d z y=0)(cop:IsCoprime (p.r z) (p.xh y)):
  p.regular z:=by
 have e:p.r z∣p.xh z:=dvd_mul_left _ _
 have g:p.r z∣(p.xh z).derivative:=by
  apply cop.dvd_of_dvd_mul_right
  rw[d,derivative_mul] at flat
  rw[(eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)]
  exact dvd_mul_of_dvd_left e _
 rw[xh,derivative_mul] at g
 exact(dvd_add_right (dvd_mul_left _ _)).mp g
namespace Reduced
variable {p}(v:p.Reduced)
theorem pc_div{z:K}(reg:p.regular z)(y:K)(s:p.Strip z y)(U:K[X]):
  p.r z∣s.u z^2*(v.pc z y*U).derivative:=by
 have reg:p.r z∣s.u z*(p.r z).derivative:=by
  unfold regular at reg
  rw[s.ez,mul_assoc] at reg
  exact s.cop.dvd_of_dvd_mul_left reg
 let V:=j.h y*v.t*v.u z y*U
 have e:v.pc z y*U=p.r z*V:=by unfold pc V;ring
 rw[e,derivative_mul,mul_add,sq,mul_assoc (s.u z),<-mul_assoc (s.u z) (p.r z).derivative]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left reg _) _)
   (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
theorem e_div(w:f.Rich){z:K}(reg:p.regular z)(y:K)(s:p.Strip z y):
  p.r z∣v.nE w z y s:=by
 have e:p.r z∣p.smxh s.u z:=dvd_mul_left _ _
 exact dvd_add
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (e.trans (dvd_pow_self _ (by decide:2≠0))) _) _)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _) _))
  (v.pc_div reg y s _)
end Reduced
end
section
open Twin
namespace Reduced
variable {p}(v:p.Reduced)
section
structure Ratio (w:f.Rich)(z y:K) where
 hz:p.Good z
 hy:p.Good y
 same:(p.r z).natDegree=(p.r y).natDegree
 ord:(j.h z).natDegree<=(j.h y).natDegree
 s:p.Strip z y
 c:K[X]
 d:K[X]
 c2:v.nA w z y s=c^2
 d2:v.nD w z y s=d^2
 hit:f.H^2∣pi (f:=f) z^2*(c+d*(f.msg z)^2)
 sd:(p.r y)^2∣d
theorem ratio(w:f.Rich){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(flat:p.d z y=0)(ord:(j.h z).natDegree<=(j.h y).natDegree)(s:p.Strip z y):
  Nonempty (v.Ratio w z y):=by
 have a:=v.flatA w z y hz hy flat
 have b:=v.flatE w z y hz hy flat
 rw[v.scaleA w _ _ s,derivative_mul,uc9,zero_mul,zero_add] at a
 rw[v.scaleE w _ _ s,derivative_mul,uc9,zero_mul,zero_add] at b
 obtain⟨c,ce⟩:=(uiP _).mp ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ s.bn))
 obtain⟨e,ee⟩:=(uiP _).mp ((mul_eq_zero.mp b).resolve_left (pow_ne_zero _ s.bn))
 let d:=p.r y^2*(v.t^2*e)
 have de:v.nD w z y s=d^2:=by rw[nD,ee];unfold d;ring
 refine⟨hz,hy,same,ord,s,c,d,ce,de,?_,dvd_mul_right _ _⟩
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:=v.pull_hit w z y s hz hy same flat
 rw[ce,de,show (f.msg z)^4=((f.msg z)^2)^2 by ring,
   <-mul_pow,<-add_pow_char c (d*(f.msg z)^2) 2] at h
 rw[<-pow_mul,mul_pow,<-pow_mul]
 exact h
namespace Ratio
variable {v}{w:f.Rich}{z y:K}(a:v.Ratio w z y)
theorem dc(wide:f.Wider):
  2*a.c.natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5860555+p.hcap z+(a.s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree /\
  (94000<(pi (f:=f) z).natDegree+f.low51->2*a.c.natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5842300+p.hcap z+(a.s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree) /\
  (195800<=(denominator (f.a z)).natDegree->2*a.c.natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5854000+p.hcap z+(a.s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree) /\
  (2*a.c.natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5854000+p.hcap z+(a.s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree\/2*a.c.natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.uxH z<=5860555+(a.s.u z).natDegree+(a.s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree):=by
 have b:=v.degC w wide a.hz a.hy a.same a.ord a.s
 simp only[a.c2,natDegree_pow] at b
 exact b
theorem dd(wide:f.Wider):
  4*a.d.natDegree+3*f.low51+(pi (f:=f) z).natDegree<=2951726+2*p.hcap z+2*(a.s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree:=by
 have b:=v.degD w wide a.hz a.hy a.same a.ord a.s
 rw[a.d2,natDegree_pow] at b
 omega
theorem dd79(wide:f.Wider):
  4*a.d.natDegree+4*f.low51+2*(pi (f:=f) z).natDegree<=3045726+2*p.hcap z+2*(a.s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree /\
  (94000<(pi (f:=f) z).natDegree+f.low51->4*a.d.natDegree+4*f.low51+2*(pi (f:=f) z).natDegree<=3018678+2*p.hcap z+2*(a.s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree):=by
 have b:=v.degD79 w wide a.hz a.hy a.same a.ord a.s
 rw[a.d2,natDegree_pow] at b
 constructor<;>omega
theorem dsmall(wide:f.Wider):a.d.natDegree<=1170000:=by
 have:=a.dd wide
 have:=p.cap a.s a.hz
 have:=p.cap2 a.hz
 have:=p.cap1 z
 have:=a.hz.hw
 have:=a.hz.rg
 have:=v.td wide a.hz
 omega
theorem dn(en:v.cE w z y≠0):a.d≠0:=by
 have en:v.nE w z y a.s≠0:=by
  intro h
  apply en
  rw[v.scaleE w _ _ a.s,h,mul_zero]
 intro n
 exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 v.tn) (pow_ne_zero 4 a.hy.rn)) en
  (by rw[show v.t^4*p.r y^4*v.nE w z y a.s=v.nD w z y a.s from rfl,a.d2,n,zero_pow (by decide:2≠0)])
theorem cross_dvd{x:K}(b:v.Ratio w z x):
  f.H^2∣pi (f:=f) z^2*(a.c*b.d+b.c*a.d):=by
 convert dvd_sub (dvd_mul_of_dvd_left a.hit b.d) (dvd_mul_of_dvd_left b.hit a.d) using 1
 linear_combination pi (f:=f) z^2*b.c*a.d*CharTwo.two_eq_zero (R:=K[X])
end Ratio
end
namespace Ratio
variable {v}{w:f.Rich}{z y:K}(a:v.Ratio w z y)
section
private theorem u99{s u:K[X]}(dvd:f.H^2∣s^11*u):
  f.H^2∣s^2*u:=by
 obtain⟨g,d,t,_,cp,eH,es⟩:=udK.split_pair (B:=s) (Or.inl f.hn)
 have gs:g∣s:=⟨t,es⟩
 have cop:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have cs:IsCoprime d s:=by rw[es];exact cop.mul_right cp
 have d0:d^2∣s^11*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 2).trans dvd
 have du:d^2∣u:=(show IsCoprime (d^2) (s^11) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
 rw[eH,mul_pow]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd gs 2) du
private theorem pole49{P t R V:K[X]}(square: ∃s:K[X],P=s^2)
  (cut:t^4∣P)(cop:IsCoprime R f.H)(hit:f.H^2∣P^2*V)(paid:R*t^3∣V):
  f.H^2*R*t^5∣P*V:=by
 obtain⟨s,e⟩:=square
 obtain⟨m,hm⟩:t^2∣s:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e];exact cut
 obtain⟨Q,hQ⟩:=paid
 rw[hm] at e
 have h:f.H^2∣(t*m)^11*Q:=by
  apply(show IsCoprime (f.H^2) R from cop.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at hit
  convert dvd_mul_of_dvd_left hit (m^7) using 1
  ring
 obtain⟨u,hu⟩:=u99 h
 refine⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^5*((t*m)^2*Q):=by ring
  _=_:=by rw[hu];ring
private theorem cA49{x:K}(b:v.Ratio w z x)(reg:p.regular z):
  p.r z*v.t^2∣b.c^2:=by
 rw[<-b.c2,nA]
 have e:p.r z∣p.smxh b.s.u z:=dvd_mul_left _ _
 have d (k:ℕ)(h:k≠0):p.r z∣b.s.u z^2*p.r z^k:=
  dvd_mul_of_dvd_right (dvd_pow_self _ h) _
 apply dvd_add
 ·apply dvd_add
  ·apply dvd_add
   ·apply dvd_add
    ·exact dvd_mul_of_dvd_left (mul_dvd_mul (d 6 (by decide)) (pow_dvd_pow _ (by decide:2<=6))) _
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
     (pow_dvd_pow _ (by decide:2<=6))) _
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 4 (by decide))
    (pow_dvd_pow _ (by decide:2<=4))) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 2 (by decide)) dvd_rfl) _) _
 rw[show b.s.u z^2*p.r x^4*v.t^4*(v.pc z x*j.Pz z).derivative=
  (b.s.u z^2*(v.pc z x*j.Pz z).derivative*p.r x^4)*v.t^4 by ring]
 exact mul_dvd_mul (dvd_mul_of_dvd_left (v.pc_div reg x b.s _) _) (pow_dvd_pow _ (by decide:2<=4))
private theorem uAlj{x:K}(b:v.Ratio w z x)(reg:p.regular z):
  p.r z*v.t^3∣a.c*b.d:=by
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:p.r z*v.t^4∣b.d^2:=by
  rw[<-b.d2,nD,mul_comm (v.t^4*p.r x^4)]
  exact mul_dvd_mul (v.e_div w reg x b.s) (dvd_mul_right _ _)
 rw[mul_pow a.c,show (p.r z*v.t^3)^2=(p.r z*v.t^2)*(p.r z*v.t^4) by ring]
 exact mul_dvd_mul (cA49 a reg) h
theorem cross{x:K}(b:v.Ratio w z x)(wide:f.Wider)(reg:p.regular z):
  a.c*b.d=b.c*a.d:=by
 let V:=a.c*b.d+b.c*a.d
 have cut:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply uAEV d
  obtain⟨q0,eq⟩:=d
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have d0:f.H^2*p.r z*v.t^5∣pi (f:=f) z*V:=
  pole49 ((uiP _).mp (uAEU (f.a z))) cut a.hz.cop (a.cross_dvd b)
   (dvd_add (a.uAlj b reg) (b.uAlj a reg))
 have vn:V=0:=by
  by_contra n
  have d:=natDegree_le_of_dvd d0 (mul_ne_zero
    (uASs (f.an _ a.hz.mem)) n)
  rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) a.hz.rn) (pow_ne_zero _ v.tn),
   natDegree_mul (pow_ne_zero _ f.hn) a.hz.rn,natDegree_pow,natDegree_pow] at d
  have b0:=d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_add_le _ _).trans
   (max_le_max natDegree_mul_le natDegree_mul_le))))
  have:=(a.dc wide).1
  have:=a.dd wide
  have:=(b.dc wide).1
  have:=b.dd wide
  have:=p.cap b.s b.hz
  have:=p.cap a.s a.hz
  have:=p.cap1 z
  have:=p.cap2 a.hz
  have:=v.td wide a.hz
  have:=p.pi_short wide a.hz
  have:=v.td4 a.hz
  have:=uvx (f:=f)
  have:=f.hd
  omega
 exact(eq_neg_of_add_eq_zero_left vn).trans (CharTwo.neg_eq _)
theorem c_dvd{x:K}(b:v.Ratio w z x)(wide:f.Wider)(reg:p.regular z)
  (cop:IsCoprime (p.r y) b.d):(p.r y)^2∣a.c:=by
 apply cop.pow_left.dvd_of_dvd_mul_right
 rw[a.cross b wide reg]
 exact dvd_mul_of_dvd_right a.sd _
set_option maxHeartbeats 4800000 in
theorem cd_flat(wide:f.Wider):
  (a.c*a.d).derivative=0:=by
 have deriv {A:K[X]}(d:f.H^2∣A):f.H^2∣A.derivative:=by
  obtain⟨B,h⟩:=d
  rw[h,derivative_mul,uc9,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have h:=deriv
   (dvd_mul_of_dvd_left a.hit a.d)
 rw[show pi (f:=f) z^2*(a.c+a.d*f.msg z^2)*a.d=
   pi (f:=f) z^2*(a.c*a.d+(a.d*f.msg z)^2) by ring,
   derivative_mul,uc9,derivative_add,uc9,
   zero_mul,zero_add,add_zero] at h
 obtain⟨e,eq⟩:=a.sd
 have de:a.c*a.d=p.r y^2*(a.c*e):=by rw[eq];ring
 rw[de,derivative_mul,uc9,zero_mul,zero_add,mul_left_comm] at h
 rw[de,derivative_mul,uc9,zero_mul,zero_add]
 have h1:=(a.hy.cop.symm.pow).dvd_of_dvd_mul_left h
 have h2:f.H^2∣pi (f:=f) z*(a.c*e).derivative:=by
  obtain⟨s,hs⟩:=(uiP _).mp (uAEU (f.a z))
  unfold pi at h1 ⊢
  rw[hs] at h1 ⊢
  apply u99
  convert dvd_mul_of_dvd_left h1 (s^7) using 1
  ring
 by_cases n:e=0
 ·rw[n,mul_zero,map_zero,mul_zero]
 have de0:=v.degD2 w wide a.hz a.hy a.same a.ord a.s
 rw[a.d2,natDegree_pow] at de0
 rw[eq,natDegree_mul (pow_ne_zero _ a.hy.rn) n,natDegree_pow,<-a.same] at de0
 suffices (a.c*e).derivative=0 by rw[this,mul_zero]
 by_contra bad
 have d:=natDegree_le_of_dvd h2 (mul_ne_zero (uASs (f.an _ a.hz.mem)) bad)
 rw[natDegree_pow] at d
 have qx:=d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_derivative_le _).trans
  ((Nat.sub_le _ _).trans natDegree_mul_le))))
 have pay:2*p.hcap z+2*(a.s.u z).natDegree+8*(p.r z).natDegree+(pi (f:=f) z).natDegree<=
   906900+f.low51+2*j.uxH z:=by
  have k:=p.cap2 a.hz
  have dz:=a.s.dz
  have sc:=(j.u5R z (p.a_upper a.hz)).2.1
  have ac:(f.a z).natDegree=j.A.natDegree+(j.h z).natDegree:=by
   rw[j.ea z a.hz.mem,natDegree_mul (j.hn z a.hz.mem) j.an,add_comm]
  have r:=unP _ (f.an z a.hz.mem)
  clear*-k dz sc ac r
  unfold pi
  omega
 have dc:=a.dc wide
 have td:=v.td4 a.hz
 have uv:=uvx (f:=f)
 clear*-qx dc td uv de0 pay
 by_cases h:(pi (f:=f) z).natDegree+f.low51<=94000
 ·have e2:=de0.2 h
  have c:=dc.1
  clear dc de0
  omega
 have c:=dc.2.1 (lt_of_not_ge h)
 have e2:=de0.1
 clear dc de0
 omega
end
section
def norm:=j.A*a.c^2+f.H*j.B z*(a.c*a.d)+j.Pz z*a.d^2
theorem norm_ne(wide:f.Wider)(n:a.d≠0):a.norm≠0:=by
 intro h
 obtain⟨B,e⟩:=(uiP _).mp (a.cd_flat wide)
 apply f.noRoot z a.hz.mem B a.d n
 rw[j.ea _ a.hz.mem,show f.b z=j.h z*j.B z from j.eb z a.hz.mem,
  show f.c z=j.h z*j.Pz z from j.ec z a.hz.mem,
  show B^4=(B^2)^2 by ring,<-e]
 unfold norm at h
 linear_combination j.h z*a.d^2*h
theorem norm_h:f.H^3∣pi (f:=f) z^3*a.norm:=by
 have high:f.H^4∣pi (f:=f) z^4*(a.c^2+a.d^2*f.msg z^4):=by
  have d:=pow_dvd_pow_of_dvd a.hit 2
  rw[<-pow_mul,mul_pow,<-pow_mul,add_pow_char _ _ 2,mul_pow,<-pow_mul] at d
  exact d
 have lower:f.H^3∣pi (f:=f) z^3*(a.c^2+a.d^2*f.msg z^4):=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  rw[<-pow_mul,mul_pow,<-pow_mul,show (3:ℕ)*4=4*3 from rfl,pow_mul,pow_mul]
  exact(pow_dvd_pow_of_dvd high 3).trans
   (by rw[mul_pow];exact mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:3<=4)))
 have mid:=mul_dvd_mul_left f.H a.hit
 rw[<-pow_succ' _ 2] at mid
 have base:=j.local_eq z
 convert dvd_sub (dvd_add (dvd_mul_of_dvd_left lower j.A)
   (dvd_mul_of_dvd_left mid (pi (f:=f) z*j.B z*a.d)))
    (dvd_mul_of_dvd_left base (pi (f:=f) z^3*a.d^2)) using 1
 unfold norm
 linear_combination pi (f:=f) z^3*j.Pz z*a.d^2*CharTwo.two_eq_zero (R:=K[X])
theorem norm_s(c:(p.r y)^2∣a.c):(p.r y)^4∣a.norm:=by
 have d:=a.sd
 have cd:=mul_dvd_mul c d
 have cc:=mul_dvd_mul c c
 have dd:=mul_dvd_mul d d
 rw[<-pow_add] at cd cc dd
 unfold norm
 rw[sq a.c,sq a.d]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right cc _) (dvd_mul_of_dvd_right cd _))
  (dvd_mul_of_dvd_right dd _)
end
section
theorem uCbk(wide:f.Wider):
  a.norm.natDegree+2*(pi (f:=f) z).natDegree+3*f.low51<=6291455+5*(p.r z).natDegree+6*v.t.natDegree:=by
 have b:100*((j.B z).natDegree+(j.h z).natDegree)+50*(pi (f:=f) z).natDegree<=
   35932800+100*j.uxH z+14*f.low51 /\
   ((pi (f:=f) z).natDegree+f.low51<=94000->100*((j.B z).natDegree+(j.h z).natDegree)+50*(pi (f:=f) z).natDegree<=35814500+100*j.uxH z+14*f.low51):=by
  have bb:=a.hz.bg
  have bg:=a.hz.bg72
  have sa:=a.hz.aa71
  have sb:=a.hz.spanB
  have span:=f.span75lo.2.1
  have ww:=wide z a.hz.mem
  have sf:=a.hz.bg53
  have sg:=a.hz.bg75
  have ps:=p.pi_short wide a.hz
  have eq:=Twin.unP _ (f.an z a.hz.mem)
  have up:=(j.u5R z (p.a_upper a.hz)).2.1
  have mul:(f.a z).natDegree=(j.h z).natDegree+j.A.natDegree:=by
   rw[j.ea z a.hz.mem,natDegree_mul (j.hn z a.hz.mem) j.an]
  unfold pi at ps ⊢
  rw[p.r2]
  have d:=natDegree_mul_le (p:=p.g) (q:=(p.r z)^2)
  rw[natDegree_pow] at d
  constructor<;>omega
 have⟨us,hs⟩:=p.cap a.s a.hz
 have capr:=p.cap2 a.hz
 have capl:=p.cap3 z
 have sc:=(j.u5R z (p.a_upper a.hz)).2.1
 have cc:=p.uAaC a.hz a.hz
 have dc:=a.dc wide
 have dd:=a.dd79 wide
 have tot:=uvx (f:=f)
 have l:=natDegree_mul_le (p:=j.A) (q:=a.c^2)
 have m:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=j.B z))
   (natDegree_mul_le (p:=a.c) (q:=a.d)))
 have u:=natDegree_mul_le (p:=j.Pz z) (q:=a.d^2)
 rw[natDegree_pow] at l u
 have ps:=p.pi_short wide a.hz
 have room:2*(p.hcap z+(p.r z).natDegree)<=293940+f.low51:=by omega
 have cover:p.hcap z+(a.s.u z).natDegree+(p.r z).natDegree<=
   146970+(j.h z).natDegree+f.low51/2:=by omega
 have dz:=a.s.dz.1
 have near:195800>(denominator (f.a z)).natDegree ->
    100*((a.s.u z).natDegree+(p.r z).natDegree)<=14087000+36*f.low51:=by omega
 have cap80:100*(p.hcap z+(p.r z).natDegree)<=14696988+36*f.low51:=by omega
 unfold norm
 have cap:=(natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max l m)) u)
 apply(Nat.add_le_add_right (Nat.add_le_add_right cap _) _).trans
 simp only[<- max_add_add_right]
 apply max_le
 ·apply max_le
  ·clear*-sc dc cover near cap80 us hs
   omega
  ·clear*-b dc dd near cap80 ps tot us hs
   omega
 ·clear*-cc dd cover ps
  omega
private theorem uCbj{s u:K[X]}(dvd:f.H^3∣s^14*u):
  f.H^3∣s^4*u:=by
 obtain⟨g,d,t,_,cp,eH,es⟩:=udK.split_pair (B:=s) (Or.inl f.hn)
 have gs:g∣s:=⟨t,es⟩
 have cop:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have cs:IsCoprime d s:=by rw[es];exact cop.mul_right cp
 have d0:d^3∣s^14*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 3).trans dvd
 have du:d^3∣u:=(show IsCoprime (d^3) (s^14) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
 rw[eH,mul_pow]
 exact mul_dvd_mul ((pow_dvd_pow_of_dvd gs 3).trans (pow_dvd_pow _ (by decide:3<=4))) du
private theorem uCbm{P t R V:K[X]}(square: ∃s:K[X],P=s^2)
  (cut:t^4∣P)(cop:IsCoprime R f.H)(hit:f.H^3∣P^3*V)(paid:R*t^2∣V):
  f.H^3*R*t^6∣P^2*V:=by
 obtain⟨s,e⟩:=square
 obtain⟨m,hm⟩:t^2∣s:=by
  apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e];exact cut
 obtain⟨Q,hQ⟩:=paid
 rw[hm] at e
 have h:f.H^3∣(t*m)^14*Q:=by
  apply(show IsCoprime (f.H^3) (R) from cop.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at hit
  convert dvd_mul_of_dvd_left hit (m^8) using 1
  ring
 obtain⟨u,hu⟩:=uCbj h
 refine⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^6*((t*m)^4*Q):=by ring
  _=_:=by rw[hu];ring
private theorem uC8O:v.t^2∣a.d:=by
 apply(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[<-pow_mul,<-a.d2,nD]
 exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
private theorem uC8S(reg:p.regular z):p.r z*v.t^2∣a.norm:=by
 have cd:p.r z*v.t^2∣a.c*a.d:=
  (mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2<=3))).trans (a.uAlj a reg)
 have dd:p.r z*v.t^4∣a.d^2:=by
  rw[<-a.d2,nD,mul_comm (v.t^4*p.r y^4)]
  exact mul_dvd_mul (v.e_div w reg y a.s) (dvd_mul_right _ _)
 unfold norm
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right (cA49 a reg) _) (dvd_mul_of_dvd_right cd _))
  (dvd_mul_of_dvd_right ((mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2<=4))).trans dd) _)
include a in
theorem not_two{x:K}(b:v.Ratio w z x)(wide:f.Wider)(reg:p.regular z)
  (cop:IsCoprime (p.r y) b.d)(en:v.cE w z y≠0):False:=by
 have cut:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply uAEV d
  obtain⟨q0,eq⟩:=d
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have ct:IsCoprime (p.r y) (v.t^2):=cop.of_isCoprime_of_dvd_right b.uC8O
 have rz:p.r z∣b.d^2:=by
  rw[<-b.d2,nD]
  exact dvd_mul_of_dvd_right (v.e_div w reg x b.s) _
 have cz:IsCoprime (p.r y) (p.r z):=
  (show IsCoprime (p.r y) (b.d^2) from cop.pow_right).of_isCoprime_of_dvd_right rz
 have div:f.H^3*((p.r y)^4*p.r z)*v.t^6∣pi (f:=f) z^2*a.norm:=by
  apply uCbm ((uiP _).mp (uAEU (f.a z))) cut
   (a.hy.cop.pow_left.mul_left a.hz.cop) a.norm_h
  rw[mul_assoc]
  exact(cz.mul_right ct).pow_left.mul_dvd (a.norm_s (a.c_dvd b wide reg cop)) (a.uC8S reg)
 have n:=mul_ne_zero (pow_ne_zero 2 (uASs (f.an z a.hz.mem)))
  (a.norm_ne wide (a.dn en))
 have k:=natDegree_le_of_dvd div n
 have pn:=mul_ne_zero (pow_ne_zero 4 a.hy.rn) a.hz.rn
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) pn) (pow_ne_zero _ v.tn),
  natDegree_pow (p:=v.t),natDegree_mul (pow_ne_zero _ f.hn) pn,
  natDegree_mul (pow_ne_zero _ a.hy.rn) a.hz.rn,natDegree_pow,natDegree_pow,<-a.same] at k
 have m:=k.trans natDegree_mul_le
 have:=v.td4 a.hz
 have:=a.uCbk wide
 rw[natDegree_pow] at m
 have:=uvx (f:=f)
 have:=a.hz.rg
 have:=p.pi_short wide a.hz
 have:=v.td wide a.hz
 have:=p.cap2 a.hz
 have:=f.hd
 omega
end
end Ratio
section
theorem azero(w:f.Rich)(wide:f.Wider){z y:K}(hz:p.Good z)(hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree)(flat:p.d z y=0)
  (ord:(j.h z).natDegree<=(j.h y).natDegree)(s:p.Strip z y)(e:v.cE w z y=0):v.cA w z y=0:=by
 have div:=v.pull_hit w z y s hz hy same flat
 rw[v.scaleE w _ _ s] at e
 have ne:=(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ s.bn)
 rw[v.scaleA w _ _ s]
 apply mul_eq_zero_of_right
 rw[nD,ne,mul_zero,zero_mul,add_zero] at div
 by_contra n
 have nn:=mul_ne_zero (pow_ne_zero 4 (uASs (f.an z hz.mem))) n
 have d:=(natDegree_le_of_dvd div nn).trans natDegree_mul_le
 have:=v.degC w wide hz hy same ord s
 have:=p.cap s hz
 rw[natDegree_pow,natDegree_pow] at d
 have:=p.cap1 z
 have:=hz.hw
 have:=hz.rg
 have:=v.td wide hz
 have:=p.pi_short wide hz
 have:=uvx (f:=f)
 have:=f.hd
 omega
structure Equiv (w:f.Rich) where
 z:K
 V:Finset K
 size:48000000<=V.card
 loss:S.card<=V.card+510000000
 hz:p.Good z
 reg:p.regular z
 good: ∀y∈V,p.Good y
 same: ∀y∈V,(p.r z).natDegree=(p.r y).natDegree
 flat: ∀y∈V,p.d z y=0
 strip:∀y∈V,Nonempty (p.Strip z y)
 ce: ∀y∈V,v.cE w z y=0
 ca: ∀y∈V,v.cA w z y=0
namespace Equiv
variable {v}{w:f.Rich}(u:v.Equiv w)
theorem pull(y:K)(hy:y∈u.V)(P Q:K[X]):
 j.h u.z^2*p.con w y (p.r y*v.t*P+v.u u.z y*Q) (p.r u.z*v.t*Q)=
  p.xh u.z*p.xh y*p.r y^4*v.t^6*p.con w u.z P Q:=by
 obtain⟨s⟩:=u.strip y hy
 have e:=v.pull w u.z y s u.hz (u.good y hy) (u.same y hy) (u.flat y hy) P Q
 rw[u.ca y hy,cD,u.ce y hy,mul_zero,zero_mul,zero_mul,zero_mul,add_zero] at e
 exact(eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
end Equiv
end
end Reduced
end
end Pencil
end LinearJet
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthLinearEquiv47
