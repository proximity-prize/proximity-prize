import ProximityPrize.SubmissionBinaryLower.JAffine53
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem Frame.grid69p3 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=1536):Cut S 532:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=1536) (c:=3) (by omega) (by omega)
 apply grid u v (flat S) 2 164 0 489 489 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+3*j.val=8*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p5 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=2560):Cut S 560:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=2560) (c:=5) (by omega) (by omega)
 apply grid u v (flat S) 4 104 0 505 505 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+5*j.val=8*i'.val+5*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p6 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=3072):Cut S 1048:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=3072) (c:=6) (by omega) (by omega)
 apply grid u v (flat S) 2 165 0 984 492 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:4*i.val+3*j.val=4*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p7 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=3584):Cut S 596:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=3584) (c:=7) (by omega) (by omega)
 apply grid u v (flat S) 6 78 0 511 511 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+7*j.val=8*i'.val+7*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p9 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=4608):Cut S 640:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=4608) (c:=9) (by omega) (by omega)
 apply grid u v (flat S) 8 64 0 504 512 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+9*j.val=8*i'.val+9*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p10 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=5120):Cut S 1088:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=5120) (c:=10) (by omega) (by omega)
 apply grid u v (flat S) 4 104 0 1010 505 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:4*i.val+5*j.val=4*i'.val+5*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p11 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=5632):Cut S 692:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=5632) (c:=11) (by omega) (by omega)
 apply grid u v (flat S) 10 55 0 511 507 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+11*j.val=8*i'.val+11*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p12 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=6144):Cut S 2080:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=6144) (c:=12) (by omega) (by omega)
 apply grid u v (flat S) 2 166 0 1980 495 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:2*i.val+3*j.val=2*i'.val+3*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p13 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=6656):Cut S 752:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=6656) (c:=13) (by omega) (by omega)
 apply grid u v (flat S) 12 50 0 511 508 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+13*j.val=8*i'.val+13*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p14 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=7168):Cut S 1144:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=7168) (c:=14) (by omega) (by omega)
 apply grid u v (flat S) 6 78 0 1022 511 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:4*i.val+7*j.val=4*i'.val+7*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
theorem Frame.grid69p15 (f:Frame S 512 4096 h l p)
  (e:S.e.natDegree=0) (deg:S.U.natDegree=7680):Cut S 821:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 obtain ⟨u,v⟩:=f.axes e (T:=7680) (c:=15) (by omega) (by omega)
 apply grid u v (flat S) 14 47 0 510 510 _ (by decide) (by rw[f.len]<;>decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have eq1:8*i.val+15*j.val=8*i'.val+15*j'.val:=by omega
  ext<;>dsimp only<;>omega
 ·decide
 ·decide
end ProximityPrize.SubmissionBinaryLower.B6444Jet
