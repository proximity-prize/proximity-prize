import ProximityPrize.SubmissionBinaryLower.LinScale60
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthLinearEquiv47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 900000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace vP
variable {f} (j:f.vP)
def uxH (z:K):=(j.A.natDegree+(j.h z).natDegree+f.AUU+1-297340)/2
theorem u5R (z:K) (h:j.A.natDegree+(j.h z).natDegree+f.AUU<=375730):
 j.uxH z<=39195/\ j.A.natDegree+(j.h z).natDegree+f.AUU<=297340+2*j.uxH z/\
 (j.uxH z=0 \/2*j.uxH z+297339<=j.A.natDegree+(j.h z).natDegree+f.AUU):=by
 unfold uxH
 omega
namespace AAA
variable {j} (p:j.AAA)
section
def Abb (z:K):=min (min 272778 (207662-2*(p.r z).natDegree)) ((8230062+72*f.AUU)/100)
theorem FzO (z:K):p.Abb z<=272778:=(min_le_left _ _).trans (min_le_left _ _)
theorem ELx {z:K} (hz:p.AJK z):p.Abb z+2*(p.r z).natDegree<=207662:=by
 have:=hz.rg
 unfold Abb
 omega
theorem I6n (z:K):100*p.Abb z<=8230062+72*f.AUU:=by unfold Abb;omega
theorem Kw {z y:K} (s:p.Bux z y) (hz:p.AJK z):
  (s.u z).natDegree<=p.Abb z/\(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
 have n:=j.hn z hz.mem
 rw[s.ez] at n
 have a:(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
  rw[s.ez,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=hz.hw
 have:=hz.usJ
 have:=uvx (f:=f)
 have:=s.rz
 have:=s.nz
 unfold Abb
 omega
theorem ItV {z y:K} (s:p.Bux z y) (hy:p.AJK y) (oY:(p.r z).natDegree=(p.r y).natDegree):
  (s.u y).natDegree<=p.Abb z/\(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
 have n:=j.hn y hy.mem
 rw[s.ey] at n
 have a:(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
  rw[s.ey,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=hy.hw
 have:=hy.usJ
 have:=uvx (f:=f)
 have:=s.ry
 have:=s.ny
 unfold Abb
 omega
theorem DnP {z:K} (hz:p.AJK z):
  j.A.natDegree+(j.h z).natDegree+f.AUU<=375730:=by
 have e:=hz.MC7
 rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an,add_comm] at e
 omega
theorem LPs (Yw:f.BTq) {z:K} (hz:p.AJK z):
  171537<=j.A.natDegree+(j.h z).natDegree:=by
 have d:=Yx.unP _ (f.an z hz.mem)
 rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
 have e:=Yw z hz.mem
 rw[j.ea _ hz.mem] at e
 omega
theorem LP8 {z:K} (hz:p.AJK z):
  (j.Pz z).natDegree+(j.h z).natDegree+f.AUU<=4570030:=by
 by_cases n:j.Pz z=0
 .rw[n,natDegree_zero]
  have:=hz.hw
  have:=uvx (f:=f)
  omega
 have e:=hz.Pik
 rw[show f.c z=j.h z*j.Pz z from j.ec _ hz.mem,
   natDegree_mul (j.hn z hz.mem) n,add_comm] at e
 omega
theorem IER {z y:K} (hz:p.AJK z) (hy:p.AJK y):
  (j.Pz z).natDegree+(j.h z).natDegree+2*f.AUU+(pi (f:=f) y).natDegree<=4618527:=by
 by_cases n:j.Pz z=0
 .rw[n,natDegree_zero]
  have hi:=hz.hw
  have lo:=uvx (f:=f)
  have pc:=Yx.unP _ (f.an y hy.mem)
  have aa:=hy.MC7
  unfold pi
  omega
 have e:=hy.Pil z hz.mem
 rw[show f.c z=j.h z*j.Pz z from j.ec _ hz.mem,
   natDegree_mul (j.hn z hz.mem) n,add_comm] at e
 unfold pi;omega
open Yx
namespace Reduced
variable {p} (v:p.Reduced)
theorem Jo8 (Yw:f.BTq) {z y:K} (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree):
  2*(v.u z y).natDegree+(pi (f:=f) z).natDegree+f.AUU+j.uxH z<=2*v.t.natDegree+2*(p.r z).natDegree+2216622/\
  ((pi (f:=f) z).natDegree+f.AUU<=94000 ->
    2*(v.u z y).natDegree+(pi (f:=f) z).natDegree+f.AUU+j.uxH z<=
      2*v.t.natDegree+2*(p.r z).natDegree+2209204):=by
 have:=p.DaH Yw hz
 have cl (y:K) (hy:p.AJK y):(j.Pz y).natDegree+(j.h y).natDegree+f.AUU<=4306351+(Px (f.a z)).natDegree:=by
  by_cases n:j.Pz y=0
  .rw[n,natDegree_zero]
   have:=hy.hw
   have:=uvx (f:=f)
   omega
  have e:=hz.I6p y hy.mem
  rw[show f.c y=j.h y*j.Pz y from j.ec _ hy.mem,natDegree_mul (j.hn y hy.mem) n] at e
  omega
 have clz:=cl z hz
 have LC:=cl y hy
 have ceq:=Yx.unP _ (f.an z hz.mem)
 have cp:(pi (f:=f) z).natDegree+(Px (f.a z)).natDegree=(j.h z).natDegree+j.A.natDegree:=by
  unfold pi
  rw[add_comm,ceq,j.ea _ hz.mem,natDegree_mul (j.hn _ hz.mem) j.an]
 have ps:=p.DaH Yw hz
 have K9:=hz.FyB
 rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at K9
 have LI:=j.u5R z (p.DnP hz)
 have π:(pi (f:=f) z).natDegree+171537<=j.A.natDegree+(j.h z).natDegree:=by
  have d:=Yx.unP _ (f.an z hz.mem)
  have b:=Yw z hz.mem
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
  rw[j.ea _ hz.mem] at b
  unfold pi
  rw[j.ea _ hz.mem]
  omega
 have bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+(pi (f:=f) z).natDegree+j.uxH z<=
   119470+j.A.natDegree+(j.h z).natDegree/\
   ((pi (f:=f) z).natDegree+f.AUU<=94000 ->
    (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+(pi (f:=f) z).natDegree+j.uxH z<=
     112051+j.A.natDegree+(j.h z).natDegree):=by
  have d:=Yx.unP _ (f.an z hz.mem)
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
  have b:=Yw z hz.mem
  have extra:=hz.Hpb
  rw[j.ea _ hz.mem] at extra
  have r:=hz.HpZ
  have LdA:=hz.Hpa
  have K8:=hz.FyB
  have sp:=j.u5R z (p.DnP hz)
  have K5:=p.DaH Yw hz
  rw[j.ea _ hz.mem] at b r LdA K8
  unfold pi at K5 ⊢
  rw[j.ea _ hz.mem] at K5 ⊢
  constructor<;>omega
 by_cases n:v.u z y=0
 .rw[n,natDegree_zero];constructor<;>omega
 have d:j.A*(v.u z y)^4=
   p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
   f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2:=by
  have e:=v.OJ z y
  rw[add_right_comm] at e
  exact (eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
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
 have:=p.LPs Yw hz
 have:=p.LPs Yw hy
 have:=p.LP8 hz
 have:=p.LP8 hy
 have:=p.IER hz hz
 have:=p.IER hy hz
 have:=f.hu
 have:=hz.bg
 have:=uvx (f:=f)
 constructor<;>omega
end Reduced
end
section
open Yx
namespace Reduced
variable {p} (v:p.Reduced)
theorem pcd (z y:K):(v.pc z y).natDegree<=(j.h y).natDegree+(p.r z).natDegree+
   v.t.natDegree+(v.u z y).natDegree:=
 natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add natDegree_mul_le (le_refl _))) (le_refl _))
theorem Hrg (w:f.ARE) (Yw:f.BTq) {z y:K} (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Bux z y):
  (v.nA w z y s).natDegree+2*(pi (f:=f) z).natDegree+3*f.AUU+2*j.uxH z<=5845298+p.Abb z+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^6)) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.BEK s.u z) (q:=p.BEK s.u y)) (le_refl (p.r y^4).natDegree))) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^4)) (le_refl (v.t^4).natDegree))) (le_refl (v.u z y^2).natDegree))) (le_refl (w.M1 y).natDegree)))
 have d:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^2)) (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^4).natDegree))) (le_refl (w.M2 y).natDegree)))
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r y^4)) (le_refl (v.t^4).natDegree))) (natDegree_derivative_le (v.pc z y*j.Pz z))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)) d)) e))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.Pz z))
 have:=p.IER hz hz
 obtain ⟨az,_,_⟩:=w.ErD z hz.mem
 obtain ⟨ay,by1,cy⟩:=w.ErD y hy.mem
 change (w.M0 z).natDegree+f.AUU<=5618604 at az
 change (w.M0 y).natDegree+f.AUU<=5618604 at ay
 change (w.M1 y).natDegree+f.AUU<=3521454 at by1
 change (w.M2 y).natDegree+f.AUU<=1424304 at cy
 have sc:(pi (f:=f) z).natDegree+f.AUU+j.uxH z<=119470:=by
  have e:=Yx.unP _ (f.an z hz.mem)
  have s:=j.u5R z (p.DnP hz)
  have d:=hz.FyB
  have q:=p.DaH Yw hz
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi at q ⊢
  rw[j.ea _ hz.mem] at q ⊢
  omega
 have K2:((pi (f:=f) z).natDegree+f.AUU<=94000/\
      (pi (f:=f) z).natDegree+f.AUU+j.uxH z<=104427) \/
     ((w.M0 z).natDegree+f.AUU<=5584945/\ (w.M0 y).natDegree+f.AUU<=5584945/\
      (w.M1 y).natDegree+f.AUU<=3487795/\ (w.M2 y).natDegree+f.AUU<=1390645):=by
  by_cases Qm:94000<(pi (f:=f) z).natDegree+f.AUU
  .have ee:=Yx.unP _ (f.an z hz.mem)
   unfold pi AUU at Qm
   have m:=w.HTf z hz.mem (by clear * - Qm ee;omega)
   exact Or.inr ⟨(m z hz.mem).1,m y hy.mem⟩
  left
  refine ⟨le_of_not_gt Qm,?_⟩
  have e:=Yx.unP _ (f.an z hz.mem)
  have s:=j.u5R z (p.DnP hz)
  have d:=hz.FyB
  have q:=le_of_not_gt Qm
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi at q ⊢
  rw[j.ea _ hz.mem] at q ⊢
  omega
 have KX:=v.Jo8 Yw hz hy oY ord
 have:=p.DaH Yw hz
 have:=p.Kw s hz
 have:=p.ItV s hy oY
 have:(p.BEK s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.BEK s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=uvx (f:=f)
 have:=f.hd
 have span:j.uxH z<=39195:=(j.u5R z (p.DnP hz)).1
 simp only[natDegree_pow] at w0
 apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right w0 _) _) _).trans
 rcases K2 with MG|save
 .have good:=KX.2 MG.1
  omega
 omega
theorem DeB (w:f.ARE) (Yw:f.BTq) {z y:K} (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Bux z y):
  2*(v.nE w z y s).natDegree+3*f.AUU+(pi (f:=f) z).natDegree<=2942608+2*p.Abb z+2*(s.u z).natDegree+
   4*(p.r z).natDegree+4*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.BEK s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.BEK s.u z) (q:=p.BEK s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
 have K6:=j.u5R z (p.DnP hz)
 have:=p.DnP hz
 have d0:(w.M2 z).natDegree+f.AUU<=1424304:=(w.ErD z hz.mem).2.2
 have d1:(w.M2 y).natDegree+f.AUU<=1424304:=(w.ErD y hy.mem).2.2
 have K2:(pi (f:=f) z).natDegree+f.AUU<=94000 \/
      ((w.M2 z).natDegree+f.AUU<=1390645/\ (w.M2 y).natDegree+f.AUU<=1390645):=by
  by_cases Qm:94000<(pi (f:=f) z).natDegree+f.AUU
  .have ee:=Yx.unP _ (f.an z hz.mem)
   unfold pi AUU at Qm
   have m:=w.HTf z hz.mem (by clear * - Qm ee;omega)
   exact Or.inr ⟨(m z hz.mem).2.2,(m y hy.mem).2.2⟩
  exact Or.inl (le_of_not_gt Qm)
 have:=v.Jo8 Yw hz hy oY ord
 have:=p.DaH Yw hz
 have:=p.Kw s hz
 have:=p.ItV s hy oY
 have:(p.BEK s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.BEK s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=uvx (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 unfold nE
 omega
theorem Hrh (w:f.ARE) (Yw:f.BTq) {z y:K} (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Bux z y):
  2*(v.nD w z y s).natDegree+3*f.AUU+(pi (f:=f) z).natDegree<=2942608+2*p.Abb z+2*(s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree:=by
 have d:=v.DeB w Yw hz hy oY ord s
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=v.t^4) (q:=p.r y^4)) (le_refl (v.nE w z y s).natDegree)))
 rw[natDegree_pow,natDegree_pow] at e
 unfold nD
 omega
theorem O8k (w:f.ARE) (Yw:f.BTq) {z y:K} (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Bux z y):
  (v.nE w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.AUU<=1616370+p.Abb z+(s.u z).natDegree+
   2*(p.r z).natDegree+2*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.BEK s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.BEK s.u z) (q:=p.BEK s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
 have K6:=j.u5R z (p.DnP hz)
 have:=p.DnP hz
 have d0:(w.M2 z).natDegree+f.AUU<=1424304:=(w.ErD z hz.mem).2.2
 have d1:(w.M2 y).natDegree+f.AUU<=1424304:=(w.ErD y hy.mem).2.2
 have L8:(pi (f:=f) z).natDegree+f.AUU<=99500 \/
     j.A.natDegree+(j.h z).natDegree+f.AUU<=316360:=by
  have e:=Yx.unP _ (f.an z hz.mem)
  have d:=hz.FyB
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi
  rw[j.ea _ hz.mem]
  omega
 have K2:(pi (f:=f) z).natDegree+f.AUU<=94000 \/
      ((w.M2 z).natDegree+f.AUU<=1390645/\ (w.M2 y).natDegree+f.AUU<=1390645):=by
  by_cases Qm:94000<(pi (f:=f) z).natDegree+f.AUU
  .have ee:=Yx.unP _ (f.an z hz.mem)
   unfold pi AUU at Qm
   have m:=w.HTf z hz.mem (by clear * - Qm ee;omega)
   exact Or.inr ⟨(m z hz.mem).2.2,(m y hy.mem).2.2⟩
  exact Or.inl (le_of_not_gt Qm)
 have:=v.Jo8 Yw hz hy oY ord
 have:=p.DaH Yw hz
 have:=p.Kw s hz
 have:=p.ItV s hy oY
 have:(p.BEK s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.BEK s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=uvx (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 unfold nE
 omega
theorem O8j (w:f.ARE) (Yw:f.BTq) {z y:K} (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Bux z y):
  (v.nD w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.AUU<=1616370+p.Abb z+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree:=by
 have d:=v.O8k w Yw hz hy oY ord s
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=v.t^4) (q:=p.r y^4)) (le_refl (v.nE w z y s).natDegree)))
 rw[natDegree_pow,natDegree_pow] at e
 unfold nD
 omega
end Reduced
end
section
def regular (z:K):=p.r z∣j.h z*(p.r z).derivative
theorem OfR (z y:K) (flat:p.d z y=0) (WU:IsCoprime (p.r z) (p.xh y)):
  p.regular z:=by
 have e:p.r z∣p.xh z:=dvd_mul_left _ _
 have g:p.r z∣(p.xh z).derivative:=by
  apply WU.dvd_of_dvd_mul_right
  rw[d,derivative_mul] at flat
  rw[(eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)]
  exact dvd_mul_of_dvd_left e _
 rw[xh,derivative_mul] at g
 exact (dvd_add_right (dvd_mul_left _ _)).mp g
namespace Reduced
variable {p} (v:p.Reduced)
theorem LXw {z:K} (reg:p.regular z) (y:K) (s:p.Bux z y) (U:K[X]):
  p.r z∣s.u z^2*(v.pc z y*U).derivative:=by
 have reg:p.r z∣s.u z*(p.r z).derivative:=by
  unfold regular at reg
  rw[s.ez,mul_assoc] at reg
  exact s.WU.dvd_of_dvd_mul_left reg
 let V:=j.h y*v.t*v.u z y*U
 have e:v.pc z y*U=p.r z*V:=by unfold pc V;ring
 rw[e,derivative_mul,mul_add,sq,mul_assoc (s.u z),<-mul_assoc (s.u z) (p.r z).derivative]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left reg _) _)
   (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
theorem Itn (w:f.ARE) {z:K} (reg:p.regular z) (y:K) (s:p.Bux z y):
  p.r z∣v.nE w z y s:=by
 have e:p.r z∣p.BEK s.u z:=dvd_mul_left _ _
 exact dvd_add
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (e.trans (dvd_pow_self _ (by decide:2≠0))) _) _)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _) _))
  (v.LXw reg y s _)
end Reduced
end
section
open Yx
namespace Reduced
variable {p} (v:p.Reduced)
section
structure Dbc (w:f.ARE) (z y:K) where
 hz:p.AJK z
 hy:p.AJK y
 oY:(p.r z).natDegree=(p.r y).natDegree
 ord:(j.h z).natDegree<=(j.h y).natDegree
 s:p.Bux z y
 c:K[X]
 d:K[X]
 c2:v.nA w z y s=c^2
 d2:v.nD w z y s=d^2
 UZ:f.H^2∣pi (f:=f) z^2*(c+d*(f.msg z)^2)
 sd:(p.r y)^2∣d
theorem ratio (w:f.ARE) {z y:K} (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Bux z y):
  Nonempty (v.Dbc w z y):=by
 have a:=v.O9F w z y hz hy flat
 have b:=v.O9G w z y hz hy flat
 rw[v.Imr w _ _ s,derivative_mul,uc9,zero_mul,zero_add] at a
 rw[v.Hax w _ _ s,derivative_mul,uc9,zero_mul,zero_add] at b
 obtain ⟨c,ce⟩:=(uiP _).mp ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ s.bn))
 obtain ⟨e,ee⟩:=(uiP _).mp ((mul_eq_zero.mp b).resolve_left (pow_ne_zero _ s.bn))
 let d:=p.r y^2*(v.t^2*e)
 have de:v.nD w z y s=d^2:=by rw[nD,ee];unfold d;ring
 refine ⟨hz,hy,oY,ord,s,c,d,ce,de,?_,dvd_mul_right _ _⟩
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:=v.LKa w z y s hz hy oY flat
 rw[ce,de,show (f.msg z)^4=((f.msg z)^2)^2 by ring,
   <-mul_pow,<-add_pow_char c (d*(f.msg z)^2) 2] at h
 rw[<-pow_mul,mul_pow,<-pow_mul]
 exact h
namespace Dbc
variable {v} {w:f.ARE} {z y:K} (a:v.Dbc w z y)
theorem dc (Yw:f.BTq):
  2*a.c.natDegree+2*(pi (f:=f) z).natDegree+3*f.AUU+2*j.uxH z<=5845298+p.Abb z+(a.s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree:=by
 have b:=v.Hrg w Yw a.hz a.hy a.oY a.ord a.s
 rw[a.c2,natDegree_pow] at b
 exact b
theorem dd (Yw:f.BTq):
  4*a.d.natDegree+3*f.AUU+(pi (f:=f) z).natDegree<=2942608+2*p.Abb z+2*(a.s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree:=by
 have b:=v.Hrh w Yw a.hz a.hy a.oY a.ord a.s
 rw[a.d2,natDegree_pow] at b
 omega
theorem Ik2 (Yw:f.BTq):a.d.natDegree<=1170000:=by
 have:=a.dd Yw
 have:=p.Kw a.s a.hz
 have:=p.ELx a.hz
 have:=p.FzO z
 have:=a.hz.hw
 have:=a.hz.rg
 have:=v.td Yw a.hz
 omega
theorem dn (en:v.cE w z y≠0):a.d≠0:=by
 have en:v.nE w z y a.s≠0:=by
  intro h
  apply en
  rw[v.Hax w _ _ a.s,h,mul_zero]
 intro n
 exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 v.tn) (pow_ne_zero 4 a.hy.rn)) en
  (by rw[show v.t^4*p.r y^4*v.nE w z y a.s=v.nD w z y a.s from rfl,a.d2,n,zero_pow (by decide:2≠0)])
theorem Oh9 {x:K} (b:v.Dbc w z x):
  f.H^2∣pi (f:=f) z^2*(a.c*b.d+b.c*a.d):=by
 convert dvd_sub (dvd_mul_of_dvd_left a.UZ b.d) (dvd_mul_of_dvd_left b.UZ a.d) using 1
 linear_combination pi (f:=f) z^2*b.c*a.d*CharTwo.two_eq_zero (R:=K[X])
end Dbc
end
namespace Dbc
variable {v} {w:f.ARE} {z y:K} (a:v.Dbc w z y)
section
private theorem u99 {s u:K[X]} (dvd:f.H^2∣s^11*u):
  f.H^2∣s^2*u:=by
 obtain ⟨g,d,t,_,cp,eH,es⟩:=udK.DD5 (B:=s) (Or.inl f.hn)
 have gs:g∣s:=⟨t,es⟩
 have WU:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have cs:IsCoprime d s:=by rw[es];exact WU.mul_right cp
 have d0:d^2∣s^11*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 2).trans dvd
 have du:d^2∣u:=(show IsCoprime (d^2) (s^11) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
 rw[eH,mul_pow]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd gs 2) du
private theorem K7 {P t R V:K[X]} (BDs:∃s:K[X],P=s^2)
  (MG:t^4∣P) (WU:IsCoprime R f.H) (UZ:f.H^2∣P^2*V) (RA:R*t^3∣V):
  f.H^2*R*t^5∣P*V:=by
 obtain ⟨s,e⟩:=BDs
 obtain ⟨m,hm⟩:t^2∣s:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e];exact MG
 obtain ⟨Q,hQ⟩:=RA
 rw[hm] at e
 have h:f.H^2∣(t*m)^11*Q:=by
  apply (show IsCoprime (f.H^2) R from WU.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at UZ
  convert dvd_mul_of_dvd_left UZ (m^7) using 1
  ring
 obtain ⟨u,hu⟩:=u99 h
 refine ⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^5*((t*m)^2*Q):=by ring
  _=_:=by rw[hu];ring
private theorem K4 {x:K} (b:v.Dbc w z x) (reg:p.regular z):
  p.r z*v.t^2∣b.c^2:=by
 rw[<-b.c2,nA]
 have e:p.r z∣p.BEK b.s.u z:=dvd_mul_left _ _
 have d (k:ℕ) (h:k≠0):p.r z∣b.s.u z^2*p.r z^k:=
  dvd_mul_of_dvd_right (dvd_pow_self _ h) _
 apply dvd_add
 .apply dvd_add
  .apply dvd_add
   .apply dvd_add
    .exact dvd_mul_of_dvd_left (mul_dvd_mul (d 6 (by decide)) (pow_dvd_pow _ (by decide:2<=6))) _
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
     (pow_dvd_pow _ (by decide:2<=6))) _
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 4 (by decide))
    (pow_dvd_pow _ (by decide:2<=4))) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 2 (by decide)) dvd_rfl) _) _
 rw[show b.s.u z^2*p.r x^4*v.t^4*(v.pc z x*j.Pz z).derivative=
  (b.s.u z^2*(v.pc z x*j.Pz z).derivative*p.r x^4)*v.t^4 by ring]
 exact mul_dvd_mul (dvd_mul_of_dvd_left (v.LXw reg x b.s _) _) (pow_dvd_pow _ (by decide:2<=4))
private theorem K3 {x:K} (b:v.Dbc w z x) (reg:p.regular z):
  p.r z*v.t^3∣a.c*b.d:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:p.r z*v.t^4∣b.d^2:=by
  rw[<-b.d2,nD,mul_comm (v.t^4*p.r x^4)]
  exact mul_dvd_mul (v.Itn w reg x b.s) (dvd_mul_right _ _)
 rw[mul_pow a.c,show (p.r z*v.t^3)^2=(p.r z*v.t^2)*(p.r z*v.t^4) by ring]
 exact mul_dvd_mul (K4 a reg) h
theorem AFX {x:K} (b:v.Dbc w z x) (Yw:f.BTq) (reg:p.regular z):
  a.c*b.d=b.c*a.d:=by
 let V:=a.c*b.d+b.c*a.d
 have MG:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply G1t d
  obtain ⟨q0,eq⟩:=d
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have d0:f.H^2*p.r z*v.t^5∣pi (f:=f) z*V:=
  K7 ((uiP _).mp (G1s (f.a z))) MG a.hz.WU (a.Oh9 b)
   (dvd_add (a.K3 b reg) (b.K3 a reg))
 have vn:V=0:=by
  by_contra n
  have d:=natDegree_le_of_dvd d0 (mul_ne_zero
    (IBC (f.an _ a.hz.mem)) n)
  rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) a.hz.rn) (pow_ne_zero _ v.tn),
   natDegree_mul (pow_ne_zero _ f.hn) a.hz.rn,natDegree_pow,natDegree_pow] at d
  have b0:=d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_add_le _ _).trans
   (max_le_max natDegree_mul_le natDegree_mul_le))))
  have:=a.dc Yw
  have:=a.dd Yw
  have:=b.dc Yw
  have:=b.dd Yw
  have:=p.Kw b.s b.hz
  have:=p.Kw a.s a.hz
  have:=p.FzO z
  have:=p.ELx a.hz
  have:=v.td Yw a.hz
  have:=p.DaH Yw a.hz
  have:=v.td4 a.hz
  have:=uvx (f:=f)
  have:=f.hd
  omega
 exact (eq_neg_of_add_eq_zero_left vn).trans (CharTwo.neg_eq _)
theorem O8Z {x:K} (b:v.Dbc w z x) (Yw:f.BTq) (reg:p.regular z)
  (WU:IsCoprime (p.r y) b.d):(p.r y)^2∣a.c:=by
 apply WU.pow_left.dvd_of_dvd_mul_right
 rw[a.AFX b Yw reg]
 exact dvd_mul_of_dvd_right a.sd _
set_option maxHeartbeats 1950000 in
theorem Or1 (Yw:f.BTq):
  (a.c*a.d).derivative=0:=by
 have deriv {A:K[X]} (d:f.H^2∣A):f.H^2∣A.derivative:=by
  obtain ⟨B,h⟩:=d
  rw[h,derivative_mul,uc9,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have h:=deriv
   (dvd_mul_of_dvd_left a.UZ a.d)
 rw[show pi (f:=f) z^2*(a.c+a.d*f.msg z^2)*a.d=
   pi (f:=f) z^2*(a.c*a.d+(a.d*f.msg z)^2) by ring,
   derivative_mul,uc9,derivative_add,uc9,
   zero_mul,zero_add,add_zero] at h
 obtain ⟨e,eq⟩:=a.sd
 have de:a.c*a.d=p.r y^2*(a.c*e):=by rw[eq];ring
 rw[de,derivative_mul,uc9,zero_mul,zero_add,mul_left_comm] at h
 rw[de,derivative_mul,uc9,zero_mul,zero_add]
 have h1:=(a.hy.WU.symm.pow).dvd_of_dvd_mul_left h
 have h2:f.H^2∣pi (f:=f) z*(a.c*e).derivative:=by
  obtain ⟨s,hs⟩:=(uiP _).mp (G1s (f.a z))
  unfold pi at h1 ⊢
  rw[hs] at h1 ⊢
  apply u99
  convert dvd_mul_of_dvd_left h1 (s^7) using 1
  ring
 by_cases n:e=0
 .rw[n,mul_zero,map_zero,mul_zero]
 have de0:=v.O8j w Yw a.hz a.hy a.oY a.ord a.s
 rw[a.d2,natDegree_pow] at de0
 rw[eq,natDegree_mul (pow_ne_zero _ a.hy.rn) n,natDegree_pow,<-a.oY] at de0
 suffices (a.c*e).derivative=0 by rw[this,mul_zero]
 by_contra KG
 have d:=natDegree_le_of_dvd h2 (mul_ne_zero (IBC (f.an _ a.hz.mem)) KG)
 rw[natDegree_pow] at d
 have qx:=d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_derivative_le _).trans
  ((Nat.sub_le _ _).trans natDegree_mul_le))))
 have:=a.dc Yw
 have:=p.Kw a.s a.hz
 have:=p.ELx a.hz
 have:=v.td Yw a.hz
 have:=p.DaH Yw a.hz
 have:=uvx (f:=f)
 have:=f.hd
 have:=(p.Jop Yw a.hz).2
 have:=a.hz.Azh.2
 have:=a.s.dz
 have:=a.s.rz
 have:=(j.u5R z (p.DnP a.hz)).2.1
 have ac:(f.a z).natDegree=j.A.natDegree+(j.h z).natDegree:=by
  rw[j.ea z a.hz.mem,natDegree_mul (j.hn z a.hz.mem) j.an,add_comm]
 have:=v.td4 a.hz
 have:=unP _ (f.an z a.hz.mem)
 have:=Yw z a.hz.mem
 unfold pi at*
 omega
end
section
def norm:=j.A*a.c^2+f.H*j.B z*(a.c*a.d)+j.Pz z*a.d^2
theorem OtL (Yw:f.BTq) (n:a.d≠0):a.norm≠0:=by
 intro h
 obtain ⟨B,e⟩:=(uiP _).mp (a.Or1 Yw)
 apply f.FH8 z a.hz.mem B a.d n
 rw[j.ea _ a.hz.mem,show f.b z=j.h z*j.B z from j.eb z a.hz.mem,
   show f.c z=j.h z*j.Pz z from j.ec z a.hz.mem,
   show B^4=(B^2)^2 by ring,<-e]
 unfold norm at h
 linear_combination j.h z*a.d^2*h
theorem O2a:f.H^3∣pi (f:=f) z^3*a.norm:=by
 have high:f.H^4∣pi (f:=f) z^4*(a.c^2+a.d^2*f.msg z^4):=by
  have d:=pow_dvd_pow_of_dvd a.UZ 2
  rw[<-pow_mul,mul_pow,<-pow_mul,add_pow_char _ _ 2,mul_pow,<-pow_mul] at d
  exact d
 have lower:f.H^3∣pi (f:=f) z^3*(a.c^2+a.d^2*f.msg z^4):=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  rw[<-pow_mul,mul_pow,<-pow_mul,show (3:ℕ)*4=4*3 from rfl,pow_mul,pow_mul]
  exact (pow_dvd_pow_of_dvd high 3).trans
   (by rw[mul_pow];exact mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:3<=4)))
 have mid:=mul_dvd_mul_left f.H a.UZ
 rw[<-pow_succ' _ 2] at mid
 have base:=j.BXD z
 convert dvd_sub (dvd_add (dvd_mul_of_dvd_left lower j.A)
   (dvd_mul_of_dvd_left mid (pi (f:=f) z*j.B z*a.d)))
    (dvd_mul_of_dvd_left base (pi (f:=f) z^3*a.d^2)) using 1
 unfold norm
 linear_combination pi (f:=f) z^3*j.Pz z*a.d^2*CharTwo.two_eq_zero (R:=K[X])
theorem O2b (c:(p.r y)^2∣a.c):(p.r y)^4∣a.norm:=by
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
theorem STg (Yw:f.BTq):
  a.norm.natDegree+2*(pi (f:=f) z).natDegree+3*f.AUU<=6291455+5*(p.r z).natDegree+6*v.t.natDegree:=by
 have b:100*((j.B z).natDegree+(j.h z).natDegree)+75*(pi (f:=f) z).natDegree+86*f.AUU<=
   38879600+100*j.uxH z:=by
  have bg:=a.hz.Hpa
  have sa:=a.hz.FyB
  have sb:=a.hz.Hg5
  have span:=f.EqW.2.1
  have ww:=Yw z a.hz.mem
  have sf:=a.hz.HpZ
  have sg:=a.hz.Hpb
  have ps:=p.DaH Yw a.hz
  have eq:=Yx.unP _ (f.an z a.hz.mem)
  have up:=(j.u5R z (p.DnP a.hz)).2.1
  have mul:(f.a z).natDegree=(j.h z).natDegree+j.A.natDegree:=by
   rw[j.ea z a.hz.mem,natDegree_mul (j.hn z a.hz.mem) j.an]
  unfold pi at ps ⊢
  rw[p.r2]
  have d:=natDegree_mul_le (p:=p.g) (q:=(p.r z)^2)
  rw[natDegree_pow] at d
  omega
 have ⟨us,hs⟩:=p.Kw a.s a.hz
 have Hpd:=p.ELx a.hz
 have L9:=p.I6n z
 have sc:=(j.u5R z (p.DnP a.hz)).2.1
 have cc:=p.IER a.hz a.hz
 have dc:=a.dc Yw
 have dd:=a.dd Yw
 have tot:=uvx (f:=f)
 have l:=natDegree_mul_le (p:=j.A) (q:=a.c^2)
 have m:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=j.B z))
   (natDegree_mul_le (p:=a.c) (q:=a.d)))
 have u:=natDegree_mul_le (p:=j.Pz z) (q:=a.d^2)
 rw[natDegree_pow] at l u
 have ps:=p.DaH Yw a.hz
 have vK:2*(p.Abb z+(p.r z).natDegree)<=289964+f.AUU:=by omega
 have cover:p.Abb z+(a.s.u z).natDegree+(p.r z).natDegree<=
   144982+(j.h z).natDegree+f.AUU/2:=by omega
 unfold norm
 have Kw:=(natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max l m)) u)
 apply (Nat.add_le_add_right (Nat.add_le_add_right Kw _) _).trans
 simp only [<-max_add_add_right]
 apply max_le
 .apply max_le
  .clear * - sc dc cover
   omega
  .have Ih3:100*(p.Abb z+(a.s.u z).natDegree+(p.r z).natDegree)<=14498131+100*(j.h z).natDegree+36*f.AUU:=by omega
   clear * - b dc dd Ih3 ps tot
   omega
 .clear * - cc dd cover ps
  omega
private theorem L6 {s u:K[X]} (dvd:f.H^3∣s^14*u):
  f.H^3∣s^4*u:=by
 obtain ⟨g,d,t,_,cp,eH,es⟩:=udK.DD5 (B:=s) (Or.inl f.hn)
 have gs:g∣s:=⟨t,es⟩
 have WU:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have cs:IsCoprime d s:=by rw[es];exact WU.mul_right cp
 have d0:d^3∣s^14*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 3).trans dvd
 have du:d^3∣u:=(show IsCoprime (d^3) (s^14) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
 rw[eH,mul_pow]
 exact mul_dvd_mul ((pow_dvd_pow_of_dvd gs 3).trans (pow_dvd_pow _ (by decide:3<=4))) du
private theorem L7 {P t R V:K[X]} (BDs:∃s:K[X],P=s^2)
  (MG:t^4∣P) (WU:IsCoprime R f.H) (UZ:f.H^3∣P^3*V) (RA:R*t^2∣V):
  f.H^3*R*t^6∣P^2*V:=by
 obtain ⟨s,e⟩:=BDs
 obtain ⟨m,hm⟩:t^2∣s:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e];exact MG
 obtain ⟨Q,hQ⟩:=RA
 rw[hm] at e
 have h:f.H^3∣(t*m)^14*Q:=by
  apply (show IsCoprime (f.H^3) (R) from WU.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at UZ
  convert dvd_mul_of_dvd_left UZ (m^8) using 1
  ring
 obtain ⟨u,hu⟩:=L6 h
 refine ⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^6*((t*m)^4*Q):=by ring
  _=_:=by rw[hu];ring
private theorem Kj:v.t^2∣a.d:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[<-pow_mul,<-a.d2,nD]
 exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
private theorem L5 (reg:p.regular z):p.r z*v.t^2∣a.norm:=by
 have cd:p.r z*v.t^2∣a.c*a.d:=
  (mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2<=3))).trans (a.K3 a reg)
 have dd:p.r z*v.t^4∣a.d^2:=by
  rw[<-a.d2,nD,mul_comm (v.t^4*p.r y^4)]
  exact mul_dvd_mul (v.Itn w reg y a.s) (dvd_mul_right _ _)
 unfold norm
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right (K4 a reg) _) (dvd_mul_of_dvd_right cd _))
  (dvd_mul_of_dvd_right ((mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2<=4))).trans dd) _)
include a in
theorem OtM {x:K} (b:v.Dbc w z x) (Yw:f.BTq) (reg:p.regular z)
  (WU:IsCoprime (p.r y) b.d) (en:v.cE w z y≠0):False:=by
 have MG:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply G1t d
  obtain ⟨q0,eq⟩:=d
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have ct:IsCoprime (p.r y) (v.t^2):=WU.of_isCoprime_of_dvd_right b.Kj
 have rz:p.r z∣b.d^2:=by
  rw[<-b.d2,nD]
  exact dvd_mul_of_dvd_right (v.Itn w reg x b.s) _
 have cz:IsCoprime (p.r y) (p.r z):=
  (show IsCoprime (p.r y) (b.d^2) from WU.pow_right).of_isCoprime_of_dvd_right rz
 have div:f.H^3*((p.r y)^4*p.r z)*v.t^6∣pi (f:=f) z^2*a.norm:=by
  apply L7 ((uiP _).mp (G1s (f.a z))) MG
   (a.hy.WU.pow_left.mul_left a.hz.WU) a.O2a
  rw[mul_assoc]
  exact (cz.mul_right ct).pow_left.mul_dvd (a.O2b (a.O8Z b Yw reg WU)) (a.L5 reg)
 have n:=mul_ne_zero (pow_ne_zero 2 (IBC (f.an z a.hz.mem)))
  (a.OtL Yw (a.dn en))
 have k:=natDegree_le_of_dvd div n
 have pn:=mul_ne_zero (pow_ne_zero 4 a.hy.rn) a.hz.rn
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) pn) (pow_ne_zero _ v.tn),
  natDegree_pow (p:=v.t),natDegree_mul (pow_ne_zero _ f.hn) pn,
  natDegree_mul (pow_ne_zero _ a.hy.rn) a.hz.rn,natDegree_pow,natDegree_pow,<-a.oY] at k
 have m:=k.trans natDegree_mul_le
 have:=v.td4 a.hz
 have:=a.STg Yw
 rw[natDegree_pow] at m
 have:=uvx (f:=f)
 have:=a.hz.rg
 have:=p.DaH Yw a.hz
 have:=v.td Yw a.hz
 have:=p.ELx a.hz
 have:=f.hd
 omega
end
end Dbc
section
theorem ItT (w:f.ARE) (Yw:f.BTq) {z y:K} (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0)
  (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Bux z y) (e:v.cE w z y=0):v.cA w z y=0:=by
 have div:=v.LKa w z y s hz hy oY flat
 rw[v.Hax w _ _ s] at e
 have ne:=(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ s.bn)
 rw[v.Imr w _ _ s]
 apply mul_eq_zero_of_right
 rw[nD,ne,mul_zero,zero_mul,add_zero] at div
 by_contra n
 have nn:=mul_ne_zero (pow_ne_zero 4 (IBC (f.an z hz.mem))) n
 have d:=(natDegree_le_of_dvd div nn).trans natDegree_mul_le
 have:=v.Hrg w Yw hz hy oY ord s
 have:=p.Kw s hz
 rw[natDegree_pow,natDegree_pow] at d
 have:=p.FzO z
 have:=hz.hw
 have:=hz.rg
 have:=v.td Yw hz
 have:=p.DaH Yw hz
 have:=uvx (f:=f)
 have:=f.hd
 omega
structure Equiv (w:f.ARE) where
 z:K
 V:Finset K
 size:48000000<=V.card
 XC:S.card<=V.card+510000000
 hz:p.AJK z
 reg:p.regular z
 good:∀y∈V,p.AJK y
 oY:∀y∈V,(p.r z).natDegree=(p.r y).natDegree
 flat:∀y∈V,p.d z y=0
 strip:∀y∈V,Nonempty (p.Bux z y)
 ce:∀y∈V,v.cE w z y=0
 ca:∀y∈V,v.cA w z y=0
namespace Equiv
variable {v} {w:f.ARE} (u:v.Equiv w)
theorem pull (y:K) (hy:y∈u.V) (P Q:K[X]):
 j.h u.z^2*p.con w y (p.r y*v.t*P+v.u u.z y*Q) (p.r u.z*v.t*Q)=
  p.xh u.z*p.xh y*p.r y^4*v.t^6*p.con w u.z P Q:=by
 obtain ⟨s⟩:=u.strip y hy
 have e:=v.pull w u.z y s u.hz (u.good y hy) (u.oY y hy) (u.flat y hy) P Q
 rw[u.ca y hy,cD,u.ce y hy,mul_zero,zero_mul,zero_mul,zero_mul,add_zero] at e
 exact (eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
end Equiv
end
end Reduced
end
end AAA
end vP
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthLinearEquiv47
