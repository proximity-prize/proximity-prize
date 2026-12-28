import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JPaint65
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower.ucG.utT
open ucw
abbrev Part := ℕ × ℕ × BF64
noncomputable abbrev Table := List Part
def ins (i j:ℕ) (a:BF64) : Table -> Table
 | [] => [(i,j,a)]
 | (u,v,b)::t =>
  if i=u /\ j=v then
   if a+b=0 then t else (i,j,a+b)::t
  else if i<u \/ (i=u /\ j<v) then (i,j,a)::(u,v,b)::t
  else (u,v,b)::ins i j a t
def join : Table -> Table -> Table
 | [],t => t
 | (i,j,a)::s,t => ins i j a (join s t)
def zoom (i j:ℕ) (a:BF64) (t:Table):Table :=
 t.map fun (u,v,b) => (i+u,j+v,FastBF64.fastMul a b)
def times : Table -> Table -> Table
 | [],_ => []
 | (i,j,a)::s,t => join (zoom i j a t) (times s t)
def twice (t:Table):Table:=t.map fun (u,v,b) => (u+u,v+v,FastBF64.fastSq b)
variable {F:Type} [Field F] (η:BF64 →+* F) (x y:F)
def atPoint : Table -> F
 | [] => 0
 | (i,j,a)::t => η a*x^i*y^j+atPoint t
theorem ins_eq (i j:ℕ) (a:BF64) (t:Table) :
 atPoint η x y (ins i j a t)=η a*x^i*y^j+atPoint η x y t:=by
 induction t with
 | nil => simp[ins,atPoint]
 | cons h t ih =>
  obtain ⟨u,v,b⟩:=h
  rw[ins]
  split
  ·rename_i h
   obtain ⟨rfl,rfl⟩:=h
   split
   ·rename_i z
    rw[atPoint,<-add_assoc,<-add_mul,<-add_mul,<-map_add,z,map_zero,zero_mul,zero_mul,zero_add]
   ·rw[atPoint,atPoint,map_add,add_mul,add_mul,add_assoc]
  ·split
   ·rw[atPoint]
   ·rw[atPoint,atPoint,ih,add_left_comm]
theorem join_eq (s t:Table) :
 atPoint η x y (join s t)=atPoint η x y s+atPoint η x y t:=by
 induction s with
 | nil => simp[join,atPoint]
 | cons h s ih =>
  obtain ⟨i,j,a⟩:=h
  rw[join,ins_eq,atPoint,ih,add_assoc]
theorem zoom_eq (i j:ℕ) (a:BF64) (t:Table) :
 atPoint η x y (zoom i j a t)=η a*x^i*y^j*atPoint η x y t:=by
 induction t with
 | nil => simp[zoom,atPoint]
 | cons h t ih =>
  obtain ⟨u,v,b⟩:=h
  change atPoint η x y ((i+u,j+v,FastBF64.fastMul a b)::zoom i j a t)=_
  rw [FastBF64.fastMul_eq]
  rw[atPoint,atPoint,ih,map_mul,pow_add,pow_add]
  ring
theorem times_eq (s t:Table) :
 atPoint η x y (times s t)=atPoint η x y s*atPoint η x y t:=by
 induction s with
 | nil => simp[times,atPoint]
 | cons h s ih =>
  obtain ⟨i,j,a⟩:=h
  rw[times,join_eq,zoom_eq,atPoint,ih,add_mul]
theorem twice_eq [CharP F 2] (s:Table) :
 atPoint η x y (twice s)=atPoint η x y s^2:=by
 induction s with
 | nil => simp[twice,atPoint]
 | cons h t ih =>
  obtain ⟨i,j,a⟩:=h
  change atPoint η x y ((i+i,j+j,FastBF64.fastSq a)::twice t)=_
  rw [FastBF64.fastSq_eq, _root_.sq]
  rw[atPoint,atPoint,ih,map_mul,pow_add,pow_add,add_pow_char _ _ 2]
  ring
end ProximityPrize.SubmissionBinaryLower.ucG.utT
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
theorem Frame.uCMz (f:Frame S 512 4096 h l p)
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
theorem Frame.uAzf (f:Frame S 512 4096 h l p)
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
theorem Frame.uCM0 (f:Frame S 512 4096 h l p)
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
theorem Frame.uAzg (f:Frame S 512 4096 h l p)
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
theorem Frame.uCM1 (f:Frame S 512 4096 h l p)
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
theorem Frame.uCMw (f:Frame S 512 4096 h l p)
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
theorem Frame.uCMx (f:Frame S 512 4096 h l p)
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
theorem Frame.uCMy (f:Frame S 512 4096 h l p)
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
theorem Frame.uAg4 (f:Frame S 512 4096 h l p)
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
theorem Frame.uAg5 (f:Frame S 512 4096 h l p)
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
theorem Frame.uAg6 (f:Frame S 512 4096 h l p)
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
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
section UnitJLinear65
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def scan (η:BF64 →+* F) (p:F[X]):F:=
 p.coeff 2 * η (elt 0xd045ae1f1f66207b)+
 p.coeff 4 * η (elt 0x253530ddf8e40696)+
 p.coeff 8 * η (elt 0xd8348c23d838c84f)+
 p.coeff 16 * η (elt 0xa786e4d7f3de3edf)+
 p.coeff 32 * η (elt 0xcc5db6b54e56c9b5)+
 p.coeff 64 * η (elt 0xb32028cb4e2073ee)
variable (η:BF64 →+* F)
theorem scan_sum (p q:F[X]): scan η (p+q)=scan η p+scan η q:=by
 simp only[scan,coeff_add];ring
theorem scan_scale (a:F) (p:F[X]):scan η (C a*p)=a*scan η p:=by
 simp only[scan,coeff_C_mul];ring
theorem scan_small {p:F[X]} (dp:p.natDegree<=1):scan η p=0:=by
 unfold scan
 simp only[coeff_eq_zero_of_natDegree_lt (show p.natDegree<2 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<4 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<8 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<16 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<32 by omega),coeff_eq_zero_of_natDegree_lt (show p.natDegree<64 by omega),zero_mul,add_zero]
theorem scan_high (q:F[X]):scan η (q*Polynomial.X^128)=0:=by
 unfold scan
 simp [coeff_mul_X_pow',show ¬128<=2 by decide,show ¬128<=4 by decide,show ¬128<=8 by decide,show ¬128<=16 by decide,show ¬128<=32 by decide,show ¬128<=64 by decide]
theorem scan0:scan η ((linear η top52))=1:=by
 have c1:((linear η top52)).coeff 2=η (elt 0x778affbe3d66a96f):=by
  exact uek η top52 1
 have c2:((linear η top52)).coeff 4=η (elt 0xc5eba22f5f53ce05):=by
  exact uek η top52 2
 have c3:((linear η top52)).coeff 8=η (elt 0xaa11931116bbc1cf):=by
  exact uek η top52 3
 have c4:((linear η top52)).coeff 16=η (elt 0x8d4f38e66dc75d6c):=by
  exact uek η top52 4
 have c5:((linear η top52)).coeff 32=η (elt 0xf942708d93b9639f):=by
  exact uek η top52 5
 have c6:((linear η top52)).coeff 64=η (elt 0xf60399a4dd9e6971):=by
  exact uek η top52 6
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[<-map_mul,<-map_add]
 rw[<-map_one η]
 exact congrArg η (by decide +kernel)
theorem scan1:scan η ((linear η base52))=0:=by
 have c1:((linear η base52)).coeff 2=η (elt 0x415ef51567df0905):=by
  exact uek η base52 1
 have c2:((linear η base52)).coeff 4=η (elt 0x9651ede8ca84bc28):=by
  exact uek η base52 2
 have c3:((linear η base52)).coeff 8=η (elt 0xadc35617ac21fd8d):=by
  exact uek η base52 3
 have c4:((linear η base52)).coeff 16=η (elt 0x5a33b8dde01ea7b5):=by
  exact uek η base52 4
 have c5:((linear η base52)).coeff 32=η (elt 0x2be76cb4474c4df3):=by
  exact uek η base52 5
 have c6:((linear η base52)).coeff 64=η (elt 0x70878191d39820e1):=by
  exact uek η base52 6
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide +kernel)
theorem scan2:scan η ((linear η low5))=0:=by
 have c1:((linear η low5)).coeff 2=η (elt 0xe4eb500ca8e7e954):=by
  exact uek η low5 1
 have c2:((linear η low5)).coeff 4=η (elt 0x60b3545d0fa0453e):=by
  exact uek η low5 2
 have c3:((linear η low5)).coeff 8=η (elt 0x5b97c47763182a81):=by
  exact uek η low5 3
 have c4:((linear η low5)).coeff 16=η (elt 0x57ae11b595aedc48):=by
  exact uek η low5 4
 have c5:((linear η low5)).coeff 32=η (elt 0x89ac285eb45d26d2):=by
  exact uek η low5 5
 have c6:((linear η low5)).coeff 64=η (elt 0xabe6d8e0784ce5e9):=by
  exact uek η low5 6
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide +kernel)
theorem scan3:scan η ((linear η base52)^2)=0:=by
 have c1:((linear η base52)^2).coeff 2=η (elt 0x76c0795493fcf409):=by
  have h:=power (linear η base52) (2^0) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c2:((linear η base52)^2).coeff 4=η (elt 0xa40ffd4e06ea1aa1):=by
  have h:=power (linear η base52) (2^1) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c3:((linear η base52)^2).coeff 8=η (elt 0x8a99eb0c5e3c1eda):=by
  have h:=power (linear η base52) (2^2) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c4:((linear η base52)^2).coeff 16=η (elt 0xef3c7477ff8d5acc):=by
  have h:=power (linear η base52) (2^3) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c5:((linear η base52)^2).coeff 32=η (elt 0xf9ac7625f5d22961):=by
  have h:=power (linear η base52) (2^4) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c6:((linear η base52)^2).coeff 64=η (elt 0x7aa50d96cb27e3b5):=by
  have h:=power (linear η base52) (2^5) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide +kernel)
theorem scan4:scan η ((linear η low5)^2)=0:=by
 have c1:((linear η low5)^2).coeff 2=η (elt 0x7f18e9ba0b7646cb):=by
  have h:=power (linear η low5) (2^0) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c2:((linear η low5)^2).coeff 4=η (elt 0x59f74ea3ff411621):=by
  have h:=power (linear η low5) (2^1) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c3:((linear η low5)^2).coeff 8=η (elt 0xdc53f376baa0a924):=by
  have h:=power (linear η low5) (2^2) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c4:((linear η low5)^2).coeff 16=η (elt 0xb9b4db8075f586dd):=by
  have h:=power (linear η low5) (2^3) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c5:((linear η low5)^2).coeff 32=η (elt 0xebd0ef484a4da6f0):=by
  have h:=power (linear η low5) (2^4) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c6:((linear η low5)^2).coeff 64=η (elt 0x83cdba216ed5fd42):=by
  have h:=power (linear η low5) (2^5) 1
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide +kernel)
theorem scan5:scan η ((linear η low5)^4)=0:=by
 have c1:((linear η low5)^4).coeff 2=η (elt 0):=by
  rw[show elt 0=(0:BF64) by decide +kernel,map_zero]
  by_contra nz
  obtain ⟨k,e,_⟩:=uiL (linear η low5) 2 2 nz
  norm_num at e;omega
 have c2:((linear η low5)^4).coeff 4=η (elt 0xc04208d30ac9e1f2):=by
  have h:=power (linear η low5) (2^0) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c3:((linear η low5)^4).coeff 8=η (elt 0xf88916c7b60ea86d):=by
  have h:=power (linear η low5) (2^1) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c4:((linear η low5)^4).coeff 16=η (elt 0x2935ef704337c28d):=by
  have h:=power (linear η low5) (2^2) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c5:((linear η low5)^4).coeff 32=η (elt 0xa4cce3a62da5910b):=by
  have h:=power (linear η low5) (2^3) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 have c6:((linear η low5)^4).coeff 64=η (elt 0xaf47b565f12e381):=by
  have h:=power (linear η low5) (2^4) 2
  rw[uek,<-map_pow] at h
  exact h.trans (congrArg η (by decide +kernel))
 unfold scan
 rw[c1,c2,c3,c4,c5,c6]
 simp only[<-map_mul,<-map_add]
 rw[<-map_zero η]
 exact congrArg η (by decide +kernel)
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJLinear65
section UnitJEnd65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem pick65 {p:F[X]} (hp:p.natDegree<128) (q:F[X]) (j i:ℕ) (hi:i<128):
 (p*q^128).coeff (i+j*128)=p.coeff i*(q.coeff j)^128:=by
 rw[coeff_mul,Finset.sum_eq_single (i,j*128)]
 ·exact congrArg (p.coeff i*·) (power q j 7)
 ·rintro ⟨a,b⟩ hab ne
  have e:a+b=i+j*128:=Finset.mem_antidiagonal.mp hab
  dsimp only
  by_cases h:p.coeff a=0
  ·rw[h,zero_mul]
  have l:=le_natDegree_of_ne_zero h
  by_cases z:(q^128).coeff b=0
  ·rw[z,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 b z
  norm_num at hk
  exact (ne (Prod.ext (by dsimp;omega) (by dsimp;omega))).elim
 simp [Finset.mem_antidiagonal]
private theorem uDaE {p q r s c d f g:F[X]}
 (dp:p.natDegree<128) (dq:q.natDegree<128) (dr:r.natDegree<128) (ds:s.natDegree<128)
 (eq:p*c^128=q*d^128+r*f^128+s*g^128) (j:ℕ):
 p*C ((c.coeff j)^128)=q*C ((d.coeff j)^128)+r*C ((f.coeff j)^128)+s*C ((g.coeff j)^128):=by
 ext i
 simp only[coeff_add,coeff_mul_C]
 by_cases hi:i<128
 ·have e:=congrArg (fun a:F[X]=>a.coeff (i+j*128)) eq
  simp only[coeff_add,pick65 dp _ _ _ hi,pick65 dq _ _ _ hi,pick65 dr _ _ _ hi,pick65 ds _ _ _ hi] at e
  exact e
 simp[coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show r.natDegree < i by omega),
  coeff_eq_zero_of_natDegree_lt (show s.natDegree < i by omega)]
private theorem uABy {t l:F[X]} (lt:l.coeff 1≠0) (ta:t.coeff 1=0) (tb:t.coeff 2≠0)
 {a b c:F} (q:t*C a+l*C b+C c=0):a=0 /\ b=0 /\ c=0:=by
 have e:=congrArg (fun p:F[X]=>p.coeff 1) q
 simp only[coeff_add,coeff_mul_C,ta,zero_mul,zero_add,coeff_C,one_ne_zero,ite_false,add_zero,coeff_zero] at e
 have bz:=(mul_eq_zero.mp e).resolve_left lt
 rw[bz,map_zero,mul_zero,add_zero] at q
 have w:=congrArg (fun p:F[X]=>p.coeff 2) q
 simp[coeff_mul_C] at w
 have az:=w.resolve_left tb
 rw[az,map_zero,mul_zero,zero_add] at q
 exact ⟨az,bz,C_injective (q.trans (map_zero C).symm)⟩
theorem uDL1 {p e l t c d f g:F[X]} (en:e≠0) (cn:c≠0)
 (dp:p.natDegree<=70) (de:e.natDegree<=4) (dl:l.natDegree<=64) (dt:t.natDegree<=64)
 (lt:l.coeff 1≠0) (ta:t.coeff 1=0) (tb:t.coeff 2≠0)
 (eq:p*c^128=t*e*d^128+l*e*f^128+e*g^128):
 ∃ a b u:F, d=C a*c /\ f=C b*c /\ g=C u*c /\
 p=e*(t*C (a^128)+l*C (b^128)+C (u^128)):=by
 have all:=uDaE (by omega) (natDegree_mul_le.trans_lt (by omega))
  (natDegree_mul_le.trans_lt (by omega)) (by omega) eq
 let j:=c.natDegree
 have live:c.coeff j≠0:=leadingCoeff_ne_zero.mpr cn
 have nz:C ((c.coeff j)^128)≠(0:F[X]):=C_ne_zero.mpr (pow_ne_zero _ live)
 let a:=d.coeff j/c.coeff j
 let b:=f.coeff j/c.coeff j
 let u:=g.coeff j/c.coeff j
 have ident:p=e*(t*C (a^128)+l*C (b^128)+C (u^128)):=by
  apply mul_right_cancel₀ nz
  rw[all]
  have da:d.coeff j=a*c.coeff j:=(div_mul_cancel₀ _ live).symm
  have db:f.coeff j=b*c.coeff j:=(div_mul_cancel₀ _ live).symm
  have du:g.coeff j=u*c.coeff j:=(div_mul_cancel₀ _ live).symm
  rw[da,db,du,mul_pow,mul_pow,mul_pow,map_mul,map_mul,map_mul]
  ring
 have sep (i:ℕ):
    d.coeff i=a*c.coeff i /\ f.coeff i=b*c.coeff i /\ g.coeff i=u*c.coeff i:=by
  have q:=all i
  rw[ident] at q
  have main:t*C ((d.coeff i)^128-(a*c.coeff i)^128)+
     l*C ((f.coeff i)^128-(b*c.coeff i)^128)+C ((g.coeff i)^128-(u*c.coeff i)^128)=0:=by
   apply mul_left_cancel₀ en
   simp only[mul_pow,map_mul,map_sub]
   linear_combination -q
  obtain ⟨da,db,du⟩:=uABy lt ta tb main
  have inj (x y:F) (v:x^128-y^128=0):x=y:=by
   have r:(x-y)^(2^7)=0:=by rw[sub_pow_char_pow _ _ 7];exact v
   exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero r)
  exact ⟨inj _ _ da,inj _ _ db,inj _ _ du⟩
 refine ⟨a,b,u,?_,?_,?_,ident⟩
 ·ext i;rw[coeff_C_mul];exact (sep i).1
 ·ext i;rw[coeff_C_mul];exact (sep i).2.1
 ·ext i;rw[coeff_C_mul];exact (sep i).2.2
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem uCWS [PerfectRing F 2] (η:BF64 →+* F):
 ∃ (t:F[X]) (z:F),(linear η low5)^2=t+(C z*Polynomial.X)^128 /\ t.natDegree<=64 /\
 t.coeff 1=0 /\ t.coeff 2≠0 /\ (linear η low5).coeff 1≠0:=by
 let l:=linear η low5
 let a:=l.coeff 64
 let z:=((frobeniusEquiv F 2).symm^[7]) (a^2)
 have dz:z^128=a^2:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 _ 7
 let v:=l-C a*Polynomial.X^64
 have dv:v.natDegree<=32:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases eq:j=64
  ·subst j;simp[v,a]
  have w:l.coeff j=0:=by
   by_contra h
   obtain ⟨i,rfl⟩:=usv η low5 j h
   have lim:2^i<=64:=(le_natDegree_of_ne_zero h).trans (ujC η low5 6 (by decide))
   have lo:5 < i:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp hj
   have hi:i<=6:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp lim
   have :i=6:=by omega
   subst i;exact eq rfl
  simp[v,w,coeff_C_mul,coeff_X_pow,eq,Ne.symm eq]
 have n:l.coeff 1≠0:=by
  have r:l.coeff 1=η (atIndex low5 0):=uek η low5 0
  rw[r]
  exact (map_ne_zero η).mpr (by decide +kernel)
 have vn:v.coeff 1≠0:=by simpa [v,coeff_C_mul,coeff_X_pow] using n
 refine ⟨v^2,z,?_,?_,?_,?_,n⟩
 ·have h:l=v+C a*Polynomial.X^64:=by unfold v;ring
  change l^2=_
  rw[h,CharTwo.add_sq,mul_pow,mul_pow,<-map_pow C z 128,dz,map_pow C a 2,<-pow_mul]
 ·rw[natDegree_pow];omega
 ·by_contra nz
  obtain ⟨k,hk,_⟩:=uiL v 1 1 nz
  norm_num at hk;omega
 ·have eq:(v^2).coeff 2=(v.coeff 1)^2:=power v 1 1
  rw[eq];exact pow_ne_zero _ vn
private theorem cash65 (η:BF64 →+* F) {t:F[X]} {z:F}
 (eq:(linear η low5)^2=t+(C z*Polynomial.X)^128) (a b u:F):
 let P:=linear η base52+(t*C (a^128)+linear η low5*C (b^128)+C (u^128))
 scan η P=0 /\ scan η (P^2)=0:=by
 intro P
 have z0:scan η ((C z*Polynomial.X)^128)=0:=by rw[mul_pow];exact scan_high _ _
 have z1:scan η (((C z*Polynomial.X)^128)^2)=0:=by
  rw[mul_pow,pow_two]
  rw[<-mul_assoc]
  exact scan_high _ _
 have st:scan η t=0:=by
  have r:=scan4 η
  rwa[eq,scan_sum,z0,add_zero] at r
 have tt:scan η (t^2)=0:=by
  have r:=scan5 η
  rw[show (4:ℕ)=2*2 by decide,pow_mul,eq,CharTwo.add_sq,scan_sum,z1,add_zero] at r
  exact r
 have sc (x:F):scan η (C x)=0:=scan_small _ (by simp)
 have rwP:P=linear η base52+(C (a^128)*t+C (b^128)*linear η low5+C (u^128)):=by unfold P;ring
 rw[rwP]
 constructor
 ·simp only[scan_sum,scan_scale,scan1,scan2,st,sc,mul_zero,add_zero]
 simp only[CharTwo.add_sq,mul_pow,<-map_pow,scan_sum,scan_scale,scan3,scan4,tt,sc,mul_zero,add_zero]
theorem end65 [PerfectRing F 2] (η:BF64 →+* F)
 {p e c d f g:F[X]} (cn:c≠0) (en:e≠0) (dp:p.natDegree<=65) (de:e.natDegree<=4)
 (mix:p*c^128=e*(linear η base52*c^128+(d^128*(linear η low5)^2+f^128*linear η low5+g^128)))
 (eq:c*e^2*linear η top52+(d*p^2+f*p*e+g*e^2)=0):False:=by
 obtain ⟨t,z,et,dt,ta,tb,nz⟩:=uCWS η
 let y:=linear η base52
 let l:=linear η low5
 let h:=linear η top52
 let v:=C z*Polynomial.X
 have dy:y.natDegree<=64:=ujC η base52 6 (by decide)
 have dl:l.natDegree<=64:=ujC η low5 6 (by decide)
 have dp':(p-e*y).natDegree<=70:=(natDegree_sub_le _ _).trans (max_le (by omega)
   (natDegree_mul_le.trans (by omega)))
 have link:(p-e*y)*c^128=t*e*d^128+l*e*f^128+e*(g+v*d)^128:=by
  change p*c^128=e*(y*c^128+(d^128*l^2+f^128*l+g^128)) at mix
  change l^2=t+v^128 at et
  rw[et] at mix
  rw[show (g+v*d)^128=g^128+(v*d)^128 from add_pow_char_pow _ _ 2 7,mul_pow]
  linear_combination mix
 obtain ⟨a,b,u,da,fb,gg,pp⟩:=uDL1 en cn dp' de dl dt nz ta tb link
 let P:=y+(t*C (a^128)+l*C (b^128)+C (u^128))
 have pet:p=e*P:=by unfold P;linear_combination pp
 have gt:g=(C u-v*C a)*c:=by rw[da] at gg;linear_combination gg
 have res:h+C a*P^2+C b*P+(C u-v*C a)=0:=by
  change c*e^2*h+(d*p^2+f*p*e+g*e^2)=0 at eq
  rw[gt,pet,da,fb] at eq
  apply mul_left_cancel₀ (mul_ne_zero cn (pow_ne_zero 2 en))
  linear_combination eq
 have deg:(C u-v*C a).natDegree<=1:=by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·simp
  apply natDegree_mul_le.trans
  simpa using (show v.natDegree<=1 from natDegree_mul_le.trans (by simp))
 obtain ⟨cp,cq⟩:=cash65 η et a b u
 change scan η P=0 at cp
 change scan η (P^2)=0 at cq
 have hh:scan η h=1:=scan0 η
 have r:=congrArg (scan η) res
 rw[scan_sum,scan_sum,scan_sum,scan_scale,scan_scale,cp,cq,scan_small η deg,hh,
   scan_small η (p:=0) (by simp)] at r
 simpa using r
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJEnd65
end
section
section UnitJConic65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 7 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%128=i
  ·have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private theorem project {A B C₀ a b c:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 128 i A=Polynomial.X^i*a^128)
 (eb:residue 128 i B=Polynomial.X^i*b^128)
 (ec:residue 128 i C₀=Polynomial.X^i*c^128):
 residue 128 i (form65 A B C₀ (p^128) (e^128))=Polynomial.X^i*(form65 a b c p e)^128:=by
 unfold form65
 rw[residue_add,residue_add,<-pow_mul,<-pow_mul, show (128*2:ℕ)=2*128 by decide,
   pow_mul,pow_mul,filterMul,filterMul,filterMul,filterMul,ea,eb,ec]
 rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private theorem uBCt (a b c p e:F[X]):
 (form65 a b c p e)^128=form65 (a^128) (b^128) (c^128) (p^128) (e^128):=by
 unfold form65
 rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private theorem push65 {a b c d f g h p e N T:F[X]} (hn:e≠0)
 (q:form65 a b c p e*h+form65 d f g p e=0) (eq:p*N=e*T):
 (a*h+d)*T^2+(b*h+f)*T*N+(c*h+g)*N^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 hn)
 unfold form65 at q
 linear_combination N^2*q-((a*h+d)*(p*N+e*T)+(b*h+f)*e*N)*eq
private theorem uvW {A B:F[X]} (nz:A≠0\/B≠0):
 ∃ i:ℕ,residue 128 i A≠0\/residue 128 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 128 (x.natDegree%128) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 ·exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩
theorem uCXW [PerfectRing F 2] (η:BF64 →+* F)
 {A B C₀ D E G p e:F[X]}
 (dA:A.natDegree<=453) (dB:B.natDegree<=453) (dC:C₀.natDegree<=453)
 (dD:D.natDegree<=453) (dE:E.natDegree<=453) (dG:G.natDegree<=517)
 (nz:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=4)) (dp:p.natDegree<=65) (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1200<max (p^128).natDegree (e^128).natDegree)
 (live:form65 A B C₀ (linear η low5) 1≠0)
 (eq:form65 A B C₀ (p^128) (e^128)*(linear η top52)^128+form65 D E G (p^128) (e^128)=0)
 (mix:p*form65 A B C₀ (linear η low5) 1=
  e*((linear η base52)*form65 A B C₀ (linear η low5) 1+form65 D E G (linear η low5) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 128 i A≠0 \/ residue 128 i B≠0 \/ (residue 128 i C₀≠0/\e.natDegree<=4):=by
  rcases nz with a|b|⟨c,de⟩
  ·obtain ⟨i,h⟩:=uvW (B:=B) (.inl a)
   exact ⟨i,by tauto⟩
  ·obtain ⟨i,h⟩:=uvW (A:=A) (.inr b)
   exact ⟨i,by tauto⟩
  obtain ⟨i,h⟩:=uvW (A:=C₀) (B:=C₀) (.inl c)
  exact ⟨i,by tauto⟩
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 obtain ⟨g,eg,dg⟩:=root i G
 let h:=linear η top52
 let y:=linear η base52
 let l:=linear η low5
 have low:form65 a b c p e*h+form65 d f g p e=0:=by
  have q:=congrArg (residue 128 i) eq
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,<-mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^7)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^7)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^7:ℕ)≠0),show (2^7:ℕ)=128 by decide,
     uBCt,uBCt] at up
 let N:=form65 (a^128) (b^128) (c^128) l 1
 let T:=form65 (d^128) (f^128) (g^128) l 1
 have rel:form65 A B C₀ l 1*T=form65 D E G l 1*N:=by
  apply uDc9 cp top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change form65 A B C₀ (p^128) (e^128)*h^128+form65 D E G (p^128) (e^128)=0 at eq
  linear_combination form65 A B C₀ (p^128) (e^128)*up-form65 (a^128) (b^128) (c^128) (p^128) (e^128)*eq
 have link:p*N=e*(y*N+T):=by
  change p*form65 A B C₀ l 1=e*(y*form65 A B C₀ l 1+form65 D E G l 1) at mix
  apply mul_left_cancel₀ live
  change form65 A B C₀ l 1*_=form65 A B C₀ l 1*_
  linear_combination N*mix-e*rel
 have nn:a≠0\/b≠0:=by
  by_contra! z
  have w:residue 128 i C₀≠0/\e.natDegree<=4:=by simpa [ea,eb,z.1,z.2] using hi
  have cn:c≠0:=by intro zz;apply w.1;simp [ec,zz]
  apply end65 η cn en dp w.2
  ·simpa only[N,T,y,l,form65,z.1,z.2,zero_pow (by decide:(128:ℕ)≠0),zero_mul,
    zero_add,one_pow,mul_one] using link
  simpa only[form65,h,z.1,z.2,zero_mul,zero_add] using low
 apply uDHC (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn
 have out:=push65 en low link
 simp only[N,T,form65,mul_one,one_pow] at out
 exact out
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem gap65 {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree<=9000)
 (eq:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩
private theorem pair65 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:325<u.natDegree) (db:b.natDegree<=325) (e:a*u+b*v=0):a=0/\b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩
private theorem uDja {A B C₀ D E G p e u:F[X]} [PerfectRing F 2] (η:BF64 →+* F)
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1200<max (p^128).natDegree (e^128).natDegree)
 (eu:u=linear η low5*e^128+p^128)
 (dA:A.natDegree<=325) (dB:B.natDegree<=325) (dC:C₀.natDegree<=325)
 (dD:D.natDegree<=325) (dE:E.natDegree<=325) (dG:G.natDegree<=325)
 (nz:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=4)) (dp:p.natDegree<=65) (cn:C₀≠0)
 (eq:linear η high5*form65 A B C₀ u (e^128)+form65 D E G u (e^128)=0)
 (mix:p*C₀=e*G):False:=by
 let y:=linear η base52
 let h:=linear η top52
 let l:=linear η low5
 have dy:y.natDegree<=64:=ujC η base52 6 (by decide)
 have dl:l.natDegree<=64:=ujC η low5 6 (by decide)
 let V:=A*l^2+B*l+C₀
 let W:=D*l^2+E*l+G
 have bound (a b c:F[X]) (da:a.natDegree<=325) (db:b.natDegree<=325) (dc:c.natDegree<=325):
    (a*l^2+b*l+c).natDegree<=453:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have dv:V.natDegree<=453:=bound A B C₀ dA dB dC
 have dw:W.natDegree<=453:=bound D E G dD dE dG
 have dd:(D+A*y).natDegree<=453:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have de:(E+B*y).natDegree<=453:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dg:(W+V*y).natDegree<=517:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have ident:form65 A B V l 1=C₀:=by
  unfold form65 V
  ring_nf
  simp [CharTwo.two_eq_zero]
 apply uCXW η (by exact dA.trans (by decide)) (by exact dB.trans (by decide))
  dv dd de dg (by by_cases za:A=0 <;> by_cases zb:B=0 <;> simp [V,za,zb] at nz ⊢ <;> tauto) dp en cp top
 ·exact ident.symm ▸ cn
 ·rw[ukN.split η] at eq
  change (y+h^128)*form65 A B C₀ u (e^128)+form65 D E G u (e^128)=0 at eq
  change u=l*e^128+p^128 at eu
  rw[eu] at eq
  change form65 A B V (p^128) (e^128)*h^128+form65 (D+A*y) (E+B*y) (W+V*y) (p^128) (e^128)=0
  unfold form65 at *
  rw[CharTwo.add_sq] at eq
  unfold W V
  linear_combination eq
 ·change p*form65 A B V l 1=e*(y*form65 A B V l 1+form65 (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[ident]
  unfold form65 V W
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) mix
private theorem gap66 {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree<=16383)
 (eq:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩
private theorem u1A {a b c u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:325<u.natDegree) (db:b.natDegree<=325) (dc:c.natDegree<=325)
 (eq:form65 a b c u v=0):a=0/\b=0/\c=0:=by
 unfold form65 at eq
 have div:u∣c:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination eq⟩
 have cz:c=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dc)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un
  rw[cz] at eq
  linear_combination eq
 obtain ⟨aa,bb⟩:=pair65 un cp du db e
 exact ⟨aa,bb,cz⟩
theorem uBgt [PerfectRing F 2] (η:BF64 →+* F) {S:Source F} {p A B C₀ D E G:F[X]}
 (f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (bottom:5568<=S.U.natDegree) (hi:S.U.natDegree<=8384)
 (dA:A.natDegree<=325) (dB:B.natDegree<=325) (dC:C₀.natDegree<=325)
 (dD:D.natDegree<=325) (dE:E.natDegree<=325) (dG:G.natDegree<=325)
 (eq:linear η high5*form65 A B C₀ S.U (S.e^S.ℓ)+form65 D E G S.U (S.e^S.ℓ)=0)
 (mix:p*C₀=S.e*G):
 A=0/\B=0/\C₀=0/\D=0/\E=0/\G=0:=by
 let h:=linear η high5
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh:h.natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 change h*form65 A B C₀ u v+form65 D E G u v=0 at eq
 by_cases lo:7488<=S.U.natDegree
 case neg =>
  have cap:(form65 D E G u v).natDegree<=16383:=by
   have su:u.natDegree<7488:=by unfold u;omega
   have sv:v.natDegree<7488:=by omega
   unfold form65
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   ·apply natDegree_mul_le.trans
    have h:(E*u).natDegree<=E.natDegree+u.natDegree:=natDegree_mul_le
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain ⟨ab,de⟩:=gap66 dh cap eq
  obtain ⟨aa,bb,cc⟩:=u1A f.un f.redU (by omega) dB dC ab
  obtain ⟨dd,ee,gg⟩:=u1A f.un f.redU (by omega) dE dG de
  exact ⟨aa,bb,cc,dd,ee,gg⟩
 by_cases z:C₀=0
 ·have zg:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold form65 at eq
   rw[z,zg] at eq
   linear_combination eq
  have cap:(D*u+E*v).natDegree<=9000:=by
   apply (natDegree_add_le _ _).trans
   apply max_le <;> apply natDegree_mul_le.trans <;> unfold u at * <;> omega
  obtain ⟨wa,wd⟩:=gap65 dh cap rel
  obtain ⟨za,zb⟩:=pair65 f.un f.redU (by omega) dB wa
  obtain ⟨zd,ze⟩:=pair65 f.un f.redU (by omega) dE wd
  exact ⟨za,zb,z,zd,ze,zg⟩
 have nz:A≠0\/B≠0\/(C₀≠0/\S.e.natDegree<=4):=by
  by_cases sm:S.e.natDegree<=4
  ·exact .inr (.inr ⟨z,sm⟩)
  suffices A≠0\/B≠0 from by tauto
  by_contra! nz
  unfold form65 at eq
  rw[nz.1,nz.2] at eq
  have rel:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination eq
  have cut:325<v.natDegree:=by omega
  obtain ⟨w,zd⟩:=pair65 vn f.redU.symm.pow_right cut dD
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact rel)
  obtain ⟨r,_⟩:=pair65 vn f.redU.symm cut dE w
  exact z (gap65 dh (dG.trans (by decide)) r).1
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1200<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply uDja (u:=S.U) η f.en cp top (by simpa only[f.len] using f.eu)
  dA dB dC dD dE dG nz (by omega) z _ mix
 unfold v at eq
 rwa[f.len] at eq
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJConic65
section UnitTower67
section EarlierProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.R67
open ucw Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def rowU:List BF64:=[elt 0x121761afcd1e7446,elt 0x4ee354161678a4f2,elt 0xcd4fbc9f1bcf7807,elt 0x3693c979cb4f5e71,elt 0xc81bcd8547a4f32a,elt 0xf6930360043a3c2b]
def rowV:List BF64:=[elt 0xd410e506ee6b42f4,elt 0xe66b46bdbe4ee744,elt 0x1a96a7b000e669e9,elt 0xa6c24e91b9e37ee5,elt 0x641eb5a1dc4f12d3]
def rowZ:List BF64:=[elt 0xc678ffadaba6fecd,elt 0x4c387c4807573991,elt 0xbd214dc87979673d,elt 0xcfc6c8982b10dce1]
private theorem lowSplit : ucw.sq low5=plus (plus rowU (ucw.scale (elt 0x6dcdd9a3750742f9) low5)) (ucw.shift 7 [elt 0xffcf359ea65baeb3]):=by decide +kernel
private theorem midSplit : ucw.sq rowU=plus (plus rowV (ucw.scale (elt 0x1341ff9970da57a0) low5)) (ucw.scale (elt 0xbee1b3f3b50da2d5) rowU):=by decide +kernel
private theorem topSplit : base52=plus (plus (plus (ucw.scale (elt 0xae6eac101943065d) low5) (ucw.scale (elt 0xa3e9a63101f270c4) rowU)) (ucw.scale (elt 0x96ef668fb658f431) rowV)) rowZ:=by decide +kernel
structure Basis (l y:F[X]) where
 u : F[X]
 v : F[X]
 z : F[X]
 q : F[X]
 a : F
 b : F
 c : F
 d : F
 e : F
 g : F
 dl : l.natDegree=64
 du : u.natDegree=32
 dv : v.natDegree=16
 dz : z.natDegree=8
 low : l^2=u+C a*l+q^128
 mid : u^2=v+C b*l+C c*u
 top : y=C d*l+C e*u+C g*v+z
def basis (η:BF64 →+* F):Basis (linear η low5) (linear η base52) where
 u:=linear η rowU
 v:=linear η rowV
 z:=linear η rowZ
 q:=linear η [elt 0xffcf359ea65baeb3]
 a:=η (elt 0x6dcdd9a3750742f9)
 b:=η (elt 0x1341ff9970da57a0)
 c:=η (elt 0xbee1b3f3b50da2d5)
 d:=η (elt 0xae6eac101943065d)
 e:=η (elt 0xa3e9a63101f270c4)
 g:=η (elt 0x96ef668fb658f431)
 dl:=udv η low5 6 unQ.1 unQ.2
 du:=udv η rowU 5 (by decide) (by decide +kernel)
 dv:=udv η rowV 4 (by decide) (by decide +kernel)
 dz:=udv η rowZ 3 (by decide) (by decide +kernel)
 low:=by
  unfold linear
  rw[<-lsq,lowSplit,lplus,lplus,lscale,lshift]
  rfl
 mid:=by
  unfold linear
  rw[<-lsq,midSplit,lplus,lplus,lscale,lscale]
  rfl
 top:=by
  unfold linear
  conv => lhs;rw[topSplit,lplus,lplus,lplus,lscale,lscale,lscale]
  rfl
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end EarlierProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.R67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def Flat (a:F[X]):Prop:=∃p:F[X],a=p^128
def Layer (P:F[X]->Prop) (u b:F[X]):Prop:=∃p q:F[X],P p /\ P q /\ b=p+q*u
structure Closed (P:F[X]->Prop):Prop where
 zero:P 0
 add:∀{a b},P a->P b->P (a+b)
 sc:∀{a b},P a->Flat b->P (a*b)
theorem flatClosed:Closed (Flat (F:=F)):=by
 constructor
 ·exact ⟨0,by simp⟩
 ·rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a+b,(add_pow_char_pow a b 2 7).symm⟩
 rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
 exact ⟨a*b,(mul_pow _ _ _).symm⟩
namespace Closed
variable {P:F[X]->Prop} (h:Closed P) {x u:F[X]}
include h
theorem lift (hx:P x) (u:F[X]):Layer P u x:=⟨x,0,hx,h.zero,by ring⟩
theorem times (hx:P x) (u:F[X]):Layer P u (x*u):=⟨0,x,h.zero,hx,by ring⟩
theorem layer (u:F[X]):Closed (Layer P u):=by
 constructor
 ·exact h.lift h.zero u
 ·rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
  exact ⟨a+c,b+d,h.add ha hc,h.add hb hd,by ring⟩
 rintro _ t ⟨a,b,ha,hb,rfl⟩ ht
 exact ⟨a*t,b*t,h.sc ha ht,h.sc hb ht,by ring⟩
theorem scale [PerfectRing F 2] (hx:P x) (a:F):P (C a*x):=by
 rw[mul_comm]
 apply h.sc hx
 let b:=((frobeniusEquiv F 2).symm^[7]) a
 have hba:b^128=a:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 a 7
 exact ⟨C b,by rw[<-map_pow,hba]⟩
end Closed
def Spaced (P:F[X]->Prop) (d:ℕ):Prop:=∀{p},P p -> d∣p.natDegree
theorem flatSpaced:Spaced (Flat (F:=F)) 128:=by
 rintro _ ⟨p,rfl⟩
 rw[natDegree_pow]
 exact dvd_mul_right _ _
theorem Spaced.down {P:F[X]->Prop} {d:ℕ} (hd:0<d)
 (h:Spaced P (2*d)) (u:F[X]) (du:u.natDegree=d):Spaced (Layer P u) d:=by
 rintro _ ⟨a,b,ha,hb,rfl⟩
 obtain ⟨x,hx⟩:=h ha
 obtain ⟨y,hy⟩:=h hb
 by_cases z:b=0
 ·rw[z,zero_mul,add_zero,hx]
  exact ⟨2*x,by ring⟩
 have nu:u≠0:=by intro eq;rw[eq,natDegree_zero] at du;omega
 have db:(b*u).natDegree=d*(2*y+1):=by rw[natDegree_mul z nu,du,hy];ring
 have da:a.natDegree=d*(2*x):=by rw[hx];ring
 have ne:a.natDegree≠(b*u).natDegree:=by
  rw[da,db]
  exact fun e=>by have:=Nat.eq_of_mul_eq_mul_left hd e;omega
 rcases lt_or_gt_of_ne ne with lt|gt
 ·rw[natDegree_add_eq_right_of_natDegree_lt lt,db];exact dvd_mul_right _ _
 rw[natDegree_add_eq_left_of_natDegree_lt gt,da];exact dvd_mul_right _ _
variable {l y:F[X]} (s:Basis l y)
abbrev L1 (l:F[X]):F[X]->Prop:=Layer Flat l
abbrev L2 {l y:F[X]} (s:Basis l y):F[X]->Prop:=Layer (L1 l) s.u
abbrev L3 {l y:F[X]} (s:Basis l y):F[X]->Prop:=Layer (L2 s) s.v
theorem close1 (l:F[X]):Closed (L1 l):=flatClosed.layer l
theorem close2:Closed (L2 s):=(close1 l).layer s.u
theorem close3:Closed (L3 s):=(close2 s).layer s.v
theorem uAmG:Spaced (L2 s) 32:=
 Spaced.down (d:=32) (by decide) (Spaced.down (d:=64) (by decide) flatSpaced l s.dl) s.u s.du
theorem uAXO:Spaced (L3 s) 16:=Spaced.down (d:=16) (by decide) (uAmG s) s.v s.dv
variable [PerfectRing F 2]
theorem firstSquare {a:F[X]} (ha:L1 l a):L2 s (a*l^2):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 have T:L1 l (c+d*l):=⟨_,_,hc,hd,rfl⟩
 have hh:=close1 l
 have h2:=close2 s
 have L:L2 s ((c+d*l)*l):=by
  have m:=hh.add (flatClosed.times hc l)
    (hh.add (hh.scale (flatClosed.times hd l) s.a)
      (flatClosed.lift (flatClosed.sc hd (show Flat (s.q^128) from ⟨_,rfl⟩)) l))
  convert h2.add (hh.lift m s.u) (hh.times (flatClosed.lift hd l) s.u) using 1
  linear_combination d*s.low
 rw[s.low,mul_add,mul_add,mul_left_comm (c+d*l) (C s.a)]
 exact h2.add (h2.add (hh.times T s.u) (h2.scale L s.a))
  (hh.lift (hh.sc T (show Flat (s.q^128) from ⟨_,rfl⟩)) s.u)
theorem firstL {a:F[X]} (ha:L1 l a):L2 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 rw[add_mul,mul_assoc,<-sq]
 exact (close2 s).add ((close1 l).lift (flatClosed.times hc l) s.u)
   (firstSquare s (flatClosed.lift hd l))
theorem secondU {a:F[X]} (ha:L2 s a):L3 s (a*s.u):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 have h1:=close1 l
 have h2:=close2 s
 have h3:=close3 s
 rw[add_mul,mul_assoc,<-sq,s.mid,mul_add,mul_add,mul_left_comm d (C s.b),mul_left_comm d (C s.c)]
 exact h3.add (h2.lift (h1.times hc s.u) s.v)
  (h3.add (h3.add (h2.times (h1.lift hd s.u) s.v)
   (h2.lift (h2.scale (firstL s hd) s.b) s.v))
    (h2.lift (h2.scale (h1.times hd s.u) s.c) s.v))
theorem secondL {a:F[X]} (ha:L2 s a):L3 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 rw[add_mul,mul_right_comm d s.u l]
 exact (close3 s).add ((close2 s).lift (firstL s hc) s.v) (secondU s (firstL s hd))
def cube (a b c d x w:F[X]):F[X]:=a*x^3+b*x^2*w+c*x*w^2+d*w^3
theorem cubeLayer {a b c d:F[X]} (ha:Flat a) (hb:Flat b) (hc:Flat c) (hd:Flat d):
 L2 s (cube a b c d l 1):=by
 have m:L1 l (b+a*l):=⟨_,_,hb,ha,rfl⟩
 have n:L1 l (d+c*l):=⟨_,_,hd,hc,rfl⟩
 convert (close2 s).add (firstSquare s m) ((close1 l).lift n s.u) using 1
 unfold cube
 ring
theorem shiftLayer {n t:F[X]} (hn:L2 s n) (ht:L2 s t):
 ∃b:F[X],L3 s b /\ y*n+t=s.z*n+b:=by
 have h:=close3 s
 refine ⟨_,h.add (h.add (h.add (h.scale (secondL s hn) s.d)
  (h.scale (secondU s hn) s.e)) (h.scale ((close2 s).times hn s.v) s.g))
  ((close2 s).lift ht s.v),?_⟩
 linear_combination n*s.top
theorem jump {n t p e:F[X]} (hn:L2 s n) (ht:L2 s t)
 (nn:n≠0) (en:e≠0) (eq:p*n=e*(y*n+t)):
 ∃i:ℕ, p.natDegree=e.natDegree+8*i /\ 0 < i:=by
 obtain ⟨b,hb,ee⟩:=shiftLayer s hn ht
 have zn:s.z≠0:=by intro q;have:=s.dz;rw[q,natDegree_zero] at this;omega
 have dz:(s.z*n).natDegree=8+n.natDegree:=by rw[natDegree_mul zn nn,s.dz]
 have dn:32∣n.natDegree:=uAmG s hn
 have db:16∣b.natDegree:=uAXO s hb
 have ne:(s.z*n).natDegree≠b.natDegree:=by omega
 have step:8∣(s.z*n+b).natDegree /\ 8+n.natDegree<=(s.z*n+b).natDegree:=by
  rcases lt_or_gt_of_ne ne with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have live:s.z*n+b≠0:=by intro q;rw[q,natDegree_zero] at step;omega
 rw[ee] at eq
 have pn:p≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero en live)
 have h:=congrArg Polynomial.natDegree eq
 rw[natDegree_mul pn nn,natDegree_mul en live] at h
 exact ⟨(p.natDegree-e.natDegree)/8,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end UnitTower67
end
