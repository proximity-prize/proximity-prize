import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{h l p:F[X]}
lemma Frame.lWE(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=1536):Pb S 532:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=1536) (c:=3) (by omega) (by omega)
 apply FU u v (flat S) 2 164 0 489 489 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:8*i.val+3*j.val=8*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.hNG(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=2560):Pb S 560:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=2560) (c:=5) (by omega) (by omega)
 apply FU u v (flat S) 4 104 0 505 505 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:8*i.val+5*j.val=8*i'.val+5*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.lVI(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=3072):Pb S 1048:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=3072) (c:=6) (by omega) (by omega)
 apply FU u v (flat S) 2 165 0 984 492 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:4*i.val+3*j.val=4*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.fxE(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=3584):Pb S 596:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=3584) (c:=7) (by omega) (by omega)
 apply FU u v (flat S) 6 78 0 511 511 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:8*i.val+7*j.val=8*i'.val+7*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.lVJ(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=4608):Pb S 640:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=4608) (c:=9) (by omega) (by omega)
 apply FU u v (flat S) 8 64 0 504 512 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:8*i.val+9*j.val=8*i'.val+9*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.lWB(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=5120):Pb S 1088:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=5120) (c:=10) (by omega) (by omega)
 apply FU u v (flat S) 4 104 0 1010 505 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:4*i.val+5*j.val=4*i'.val+5*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.lWC(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=5632):Pb S 692:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=5632) (c:=11) (by omega) (by omega)
 apply FU u v (flat S) 10 55 0 511 507 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:8*i.val+11*j.val=8*i'.val+11*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.lWD(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=6144):Pb S 2080:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=6144) (c:=12) (by omega) (by omega)
 apply FU u v (flat S) 2 166 0 1980 495 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:2*i.val+3*j.val=2*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.eiG(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=6656):Pb S 752:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=6656) (c:=13) (by omega) (by omega)
 apply FU u v (flat S) 12 50 0 511 508 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:8*i.val+13*j.val=8*i'.val+13*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.eiH(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=7168):Pb S 1144:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=7168) (c:=14) (by omega) (by omega)
 apply FU u v (flat S) 6 78 0 1022 511 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:4*i.val+7*j.val=4*i'.val+7*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
lemma Frame.eiI(f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0)(deg:S.U.natDegree=7680):Pb S 821:=by
 have b:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain⟨u,v⟩:=f.ae1 e (T:=7680) (c:=15) (by omega) (by omega)
 apply FU u v (flat S) 14 47 0 510 510 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have a:8*i.val+15*j.val=8*i'.val+15*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
