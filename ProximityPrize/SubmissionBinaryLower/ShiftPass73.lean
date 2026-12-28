import ProximityPrize.SubmissionBinaryLower.ProbeAxes72
import ProximityPrize.SubmissionBinaryLower.EDApplyFast47
import ProximityPrize.SubmissionBinaryLower.ProbeClaim72
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open umB
variable {F:Type} [Field F] [CharP F 2] {S:Source F}
def Hit (S:Source F) (y t h:ℕ):Prop:=
 ∃ M:ℕ,Cut S M /\ 1000*M <= 899376+177*y+17*t+52*h
variable {a b c d g y v:ℕ}
private theorem dg {T U m n k:ℕ} (pt:k<T) (pu:k<U)
 (sep:∀ i:Fin (m+1),∀j:Fin (n+1),
  (i.val=0 /\ j.val=0) \/ i.val*T+k< j.val*U \/ j.val*U+k< i.val*T)
 (i i':Fin (m+1)) (j j':Fin (n+1)) (x x':Fin (k+1)) (le:i.val<= i'.val)
 (he:i.val*T+j.val*U+x.val=i'.val*T+j'.val*U+x'.val):
 i=i'/\j=j'/\x=x':=by
 by_cases ll:j'.val<= j.val
 ·have b:=sep ⟨i'.val-i.val,by omega⟩ ⟨j.val-j'.val,by omega⟩
  dsimp only at b
  have a:=Nat.mul_le_mul_right T le
  have c:=Nat.mul_le_mul_right U ll
  rw[Nat.sub_mul,Nat.sub_mul] at b
  have aa:i=i':=Fin.ext (by omega)
  have cc:j=j':=Fin.ext (by omega)
  subst i' j'
  exact ⟨rfl,rfl,Fin.ext (by omega)⟩
 have a:=Nat.mul_le_mul_right T le
 have c:=Nat.mul_le_mul_right U (show j.val+1<= j'.val by omega)
 rw[Nat.add_mul,one_mul] at c
 omega
private theorem altGrid {T U m n k r M:ℕ} (u:Axis S 1 0 c 0 T) (w:Axis S a b d g U)
 (pt:k<T) (pu:k<U)
 (sep:∀ i:Fin (m+1),∀j:Fin (n+1),
  (i.val=0 /\ j.val=0) \/ i.val*T+k< j.val*U \/ j.val*U+k< i.val*T)
 (rp:0<r) (rl:r<=S.ℓ)
 (high:m*T+n*(g+U)+k<(M+1)*r)
 (count:(m*c+n*d+k+1)*r<(m+1)*(n+1)*(k+1)):Cut S M:=by
 apply grid u w (flat S) m n 0 k r M rp rl _ (by simpa using high) (by simpa using count)
 rintro ⟨i,j,l,x⟩ ⟨i',j',l',x'⟩ eq
 simp only [mul_zero,add_zero] at eq
 obtain h|h:=le_total i.val i'.val
 ·obtain ⟨rfl,rfl,rfl⟩:=dg pt pu sep i i' j j' x x' h eq
  rw[show l=l' from Fin.ext (by omega)]
 ·obtain ⟨rfl,rfl,rfl⟩:=dg pt pu sep i' i j' j x' x h eq.symm
  rw[show l=l' from Fin.ext (by omega)]
theorem uCM9 (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b 0 g 256)
 (cy:512*c+0<=y) (gy:g<=(y-256))
 (lo:4864<=y) (hi:y<=11520) (dy:512∣y-256) :
 Hit S y 256 256:=by
 by_cases sub0:y<=9984
 ·refine ⟨1772,?_,by omega⟩
  exact rect72 u w 14 15 255 117 _ 4 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 refine ⟨2760,?_,by omega⟩
 exact rect72 u w 8 6 255 37 _ 4 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem gridplain (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b 0 g v)
 (cy:512*c+0<=y) (gy:g<=(y-v))
 (lo:5120<=y) (hi:y<=11776) (dy:512∣y) (normal:¬2048∣v \/ v=10240) (dv:512∣v) (vt:v<=y):
 Hit S y v 512:=by
 have sel:v=512\/v=1024\/v=1536\/v=2560\/v=3072\/v=3584\/v=4608\/v=5120\/v=5632\/v=6656\/v=7168\/v=7680\/v=8704\/v=9216\/v=9728\/v=10240\/v=10752\/v=11264\/v=11776:=by omega
 rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·by_cases sub0:y<=11264
  ·refine ⟨1828,?_,by omega⟩
   exact rect72 u w 15 7 511 77 _ 3 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  refine ⟨2964,?_,by omega⟩
  exact rect72 u w 5 3 511 19 _ 3 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·by_cases sub0:y<=9728
  ·refine ⟨1832,?_,by omega⟩
   exact rect72 u w 15 3 1023 50 _ 2 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  refine ⟨2706,?_,by omega⟩
  exact rect72 u w 5 3 1023 21 _ 2 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·by_cases sub0:y<=11264
  ·refine ⟨1847,?_,by omega⟩
   exact rect72 u w 14 7 511 74 _ 3 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  refine ⟨2815,?_,by omega⟩
  exact altGrid (m:=5) (n:=2) (k:=1023) (r:=16) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨1865,?_,by omega⟩
  exact rect72 u w 18 7 511 84 _ 3 5 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·by_cases sub0:y<=10240
  ·refine ⟨1877,?_,by omega⟩
   exact rect72 u w 17 3 1023 54 _ 2 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  refine ⟨2815,?_,by omega⟩
  exact rect72 u w 5 2 1023 16 _ 2 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨1879,?_,by omega⟩
  exact rect72 u w 16 7 511 79 _ 3 7 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨1899,?_,by omega⟩
  exact rect72 u w 15 7 511 76 _ 3 9 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·by_cases sub0:y<=10240
  ·refine ⟨1895,?_,by omega⟩
   exact rect72 u w 14 3 1023 47 _ 2 5 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  refine ⟨2815,?_,by omega⟩
  exact rect72 u w 5 2 1023 16 _ 2 5 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨1995,?_,by omega⟩
  exact altGrid (m:=10) (n:=8) (k:=511) (r:=68) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2204,?_,by omega⟩
  exact rect72 u w 9 6 511 49 _ 3 13 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2283,?_,by omega⟩
  exact altGrid (m:=6) (n:=5) (k:=1023) (r:=37) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2363,?_,by omega⟩
  exact rect72 u w 8 5 511 39 _ 3 15 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2542,?_,by omega⟩
  exact rect72 u w 7 4 511 30 _ 3 17 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2706,?_,by omega⟩
  exact rect72 u w 5 3 1023 21 _ 2 9 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2706,?_,by omega⟩
  exact altGrid (m:=5) (n:=3) (k:=1023) (r:=21) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2829,?_,by omega⟩
  exact altGrid (m:=4) (n:=3) (k:=2047) (r:=19) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2962,?_,by omega⟩
  exact altGrid (m:=4) (n:=2) (k:=1535) (r:=14) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2815,?_,by omega⟩
  exact rect72 u w 5 2 1023 16 _ 2 11 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨3181,?_,by omega⟩
  exact rect72 u w 5 2 511 14 _ 3 23 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem uCM8 (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b 0 g 2048)
 (cy:512*c+0<=y) (gy:g<=(y-2048))
 (lo:9216<=y) (hi:y<=11776) (dy:512∣y) :
 Hit S y 2048 512:=by
 by_cases sub0:y<=9216
 ·refine ⟨2580,?_,by omega⟩
  exact rect72 u w 13 1 2047 25 _ 1 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 by_cases sub1:y<=10240
 ·refine ⟨2662,?_,by omega⟩
  exact rect72 u w 10 1 2047 20 _ 1 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 refine ⟨2815,?_,by omega⟩
 exact rect72 u w 9 1 2047 18 _ 1 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem uCNA (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b 0 g 6144)
 (cy:512*c+0<=y) (gy:g<=(y-6144))
 (lo:6144<=y) (hi:y<=11776) (dy:512∣y) (ok:y=6144\/8704<=y):
 Hit S y 6144 512:=by
 by_cases sub0:y<=6144
 ·refine ⟨2117,?_,by omega⟩
  exact altGrid (m:=2) (n:=39) (k:=2047) (r:=118) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 by_cases sub1:y<=8704
 ·refine ⟨2559,?_,by omega⟩
  exact rect72 u w 13 1 2047 25 _ 1 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 by_cases sub2:y<=9728
 ·refine ⟨2636,?_,by omega⟩
  exact rect72 u w 10 1 2047 20 _ 1 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 refine ⟨2815,?_,by omega⟩
 exact rect72 u w 9 1 2047 18 _ 1 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem gridadjust (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b 0 g 2048)
 (cy:512*c+2048<=y) (gy:g<=(y-2048))
 (lo:8704<=y) (hi:y<=8704) (dy:512∣y) :
 Hit S y 2048 512:=by
 refine ⟨2495,?_,by omega⟩
 exact rect72 u w 12 1 2047 24 _ 1 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem uCM3 (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b (2*c) g v)
 (cy:512*c+0<=y) (gy:g<=(y-8192))
 (lo:8192<=y) (hi:y<=9728) (dy:512∣y) (ok:64<=v/\v<4096/\(512∣v\/v=64\/v=128\/v=256)):
 Hit S y 8192 4096:=by
 have sel:v=64\/v=128\/v=256\/v=512\/v=1024\/v=1536\/v=2048\/v=2560\/v=3072\/v=3584:=by omega
 rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·by_cases sub0:y<=9216
  ·refine ⟨2623,?_,by omega⟩
   exact rect72 u w 1 1 63 2 _ 6 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  refine ⟨2879,?_,by omega⟩
  exact rect72 u w 1 1 63 2 _ 6 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2517,?_,by omega⟩
  exact rect72 u w 1 2 127 3 _ 5 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2047,?_,by omega⟩
  exact rect72 u w 1 1 255 3 _ 4 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2218,?_,by omega⟩
  exact rect72 u w 1 1 511 3 _ 3 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2559,?_,by omega⟩
  exact rect72 u w 1 1 1023 3 _ 2 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2252,?_,by omega⟩
  exact altGrid (m:=1) (n:=2) (k:=1023) (r:=5) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2559,?_,by omega⟩
  exact rect72 u w 3 1 2047 7 _ 1 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2662,?_,by omega⟩
  exact altGrid (m:=1) (n:=2) (k:=1023) (r:=5) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2303,?_,by omega⟩
  exact rect72 u w 2 2 1023 8 _ 2 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2559,?_,by omega⟩
  exact rect72 u w 3 2 511 9 _ 3 7 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem uCM4 (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b (2*c) g v)
 (cy:512*c+0<=y) (gy:g<=(y-8192))
 (lo:8192<=y) (hi:y<=11776) (dy:512∣y) (ok:4096<v /\ v<8192 /\ 512∣v):
 Hit S y 8192 512:=by
 have sel:v=4608\/v=5120\/v=5632\/v=6144\/v=6656\/v=7168\/v=7680:=by omega
 rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·refine ⟨2505,?_,by omega⟩
  exact rect72 u w 9 4 511 28 _ 3 9 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2506,?_,by omega⟩
  exact rect72 u w 5 3 1023 19 _ 2 5 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2486,?_,by omega⟩
  exact altGrid (m:=8) (n:=2) (k:=1023) (r:=21) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·by_cases sub0:y<=8704
  ·refine ⟨2483,?_,by omega⟩
   exact rect72 u w 10 1 2047 20 _ 1 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  by_cases sub1:y<=11264
  ·refine ⟨2681,?_,by omega⟩
   exact rect72 u w 11 1 2047 21 _ 1 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  refine ⟨3128,?_,by omega⟩
  exact rect72 u w 4 1 2047 9 _ 1 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2498,?_,by omega⟩
  exact altGrid (m:=10) (n:=2) (k:=1023) (r:=25) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2446,?_,by omega⟩
  exact rect72 u w 8 3 1023 27 _ 2 7 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2483,?_,by omega⟩
  exact rect72 u w 17 7 511 60 _ 3 15 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem uCM5 (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b (1*c) g 3072)
 (cy:512*c+0<=y) (gy:g<=2*(y-2048))
 (lo:5120<=y) (hi:y<=8704) (dy:512∣y) :
 Hit S y 2048 512:=by
 by_cases sub0:y<=6656
 ·refine ⟨1860,?_,by omega⟩
  exact rect72 u w 18 3 1023 60 _ 2 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 refine ⟨2218,?_,by omega⟩
 exact rect72 u w 17 3 1023 54 _ 2 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem uCM6 (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b (2*c) g 7168)
 (cy:512*c+0<=y) (gy:g<=2*(y-4096))
 (lo:5120<=y) (hi:y<=11776) (dy:512∣y) :
 Hit S y 4096 512:=by
 by_cases sub0:y<=6656
 ·refine ⟨1901,?_,by omega⟩
  exact rect72 u w 20 3 1023 63 _ 2 7 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 by_cases sub1:y<=8704
 ·refine ⟨2262,?_,by omega⟩
  exact rect72 u w 22 3 1023 62 _ 2 7 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 by_cases sub2:y<=10752
 ·refine ⟨2611,?_,by omega⟩
  exact rect72 u w 23 3 1023 60 _ 2 7 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 refine ⟨2980,?_,by omega⟩
 exact rect72 u w 16 3 1023 45 _ 2 7 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem uCM7 (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b (3*c) g 11264)
 (cy:512*c+0<=y) (gy:g<=2*(y-6144))
 (lo:6144<=y) (hi:y<=8192) (dy:512∣y) :
 Hit S y 6144 512:=by
 by_cases sub0:y<=7680
 ·refine ⟨2116,?_,by omega⟩
  exact rect72 u w 28 3 1023 75 _ 2 11 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 refine ⟨2468,?_,by omega⟩
 exact rect72 u w 12 3 1023 39 _ 2 11 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem uCNB (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b c g 128)
 (cy:512*c+2048<=y) (gy:g<=(y-4096))
 (lo:8704<=y) (hi:y<=10240) (dy:512∣y) :
 Hit S y 4096 4096:=by
 refine ⟨2720,?_,by omega⟩
 exact rect72 u w 35 27 127 115 _ 5 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
theorem uCNC (len:S.ℓ=512) (u:Axis S 1 0 c 0 4096)
 (w:Axis S a b c g v)
 (cy:512*c+2048<=y) (gy:g<=(y-4096))
 (lo:8704<=y) (hi:y<=11776) (dy:512∣y) (ok:256<=v/\v<4096/\(512∣v\/v=256)):
 Hit S y 4096 512:=by
 have sel:v=256\/v=512\/v=1024\/v=1536\/v=2048\/v=2560\/v=3072\/v=3584:=by omega
 rcases sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·refine ⟨2511,?_,by omega⟩
  exact rect72 u w 11 6 255 37 _ 4 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2531,?_,by omega⟩
  exact rect72 u w 5 3 511 18 _ 3 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2380,?_,by omega⟩
  exact rect72 u w 5 3 1023 20 _ 2 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2446,?_,by omega⟩
  exact altGrid (m:=6) (n:=2) (k:=1023) (r:=18) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·by_cases sub0:y<=10240
  ·refine ⟨2525,?_,by omega⟩
   exact rect72 u w 16 1 2047 30 _ 1 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  refine ⟨2796,?_,by omega⟩
  exact rect72 u w 6 1 2047 13 _ 1 1 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2508,?_,by omega⟩
  exact altGrid (m:=7) (n:=2) (k:=1023) (r:=20) u w (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2515,?_,by omega⟩
  exact rect72 u w 6 3 1023 23 _ 2 3 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
 ·refine ⟨2526,?_,by omega⟩
  exact rect72 u w 8 4 511 31 _ 3 7 rfl rfl (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
end ProximityPrize.SubmissionBinaryLower.ucG.uxY
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw Polynomial ufC
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7
private theorem highD : (Hi).natDegree=4096:=
 udv η high7 12 (by decide) (by decide +kernel)
private theorem highPack {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree<=c):
 Packed S 1 0 c 1 /\ Packed S 1 0 c Hi:=by
 let h:=Hi
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  unfold h;rw[f.high R σ x y]
  linear_combination hJ
 exact ⟨e0,e1⟩
private theorem axisHi {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree<=c):Axis S 1 0 c 0 4096:=by
 obtain ⟨a,b⟩:=highPack η f cc
 have d:=highD η
 exact ⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨Hi,by intro e;rw[e,natDegree_zero] at d;omega,d,b⟩⟩
private def uASR:uk4.Certificate 6 3 high7:=
 ⟨[elt 0xe546be7f720bfc55,elt 0x219df1ba75ca8231,elt 0x29808d3e099a7052],
  [elt 0x7414323b31d2078,elt 0xc6ccfe254930ffba,elt 0x9dbb9ed74f652f64],by decide,by decide,by decide +kernel,by decide +kernel⟩
private theorem onePack (f:Frame S 512 4096 Hi Lo p) {c:ℕ} (cc:S.e.natDegree<=c):
 Packed S 1 0 c 1:=by
 refine ⟨here S.e,(here_deg S.e).trans cc,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
private theorem hD {T:F[X]} (dt:T.natDegree<=15):(Hi+T).natDegree=4096:=by
 have hd:=highD η
 rw[natDegree_add_eq_left_of_natDegree_lt (by omega),hd]
private theorem axT (f:Frame S 512 4096 Hi Lo p) {T:F[X]} (dt:T.natDegree<=15)
 {c:ℕ} (l:Packed S 1 0 c 1) (h:Packed S 1 0 c (Hi+T)):Axis S 1 0 c 0 4096:=by
 have hd:=hD η dt
 exact ⟨⟨1,one_ne_zero,natDegree_one,l⟩,
  ⟨Hi+T,by intro u;rw[u,natDegree_zero] at hd;omega,hd,h⟩⟩
theorem narrowCut (f:Frame S 512 4096 Hi Lo p) {T:F[X]} (dt:T.natDegree<=15)
 {c:ℕ} (l:Packed S 1 0 c 1) (h:Packed S 1 0 c (Hi+T)) (ep:0<S.e.natDegree)
 (y t:ℕ) (du:S.U.natDegree=y) (lo:5120<=y) (hi:y<=8192)
 (dv:512∣y) (cy:512*c+2048<=y) (lt:2048<=t):Hit S y t 512:=by
 have go (M n r:ℕ) (high:28735+n*y<(M+1)*r)
    (size:(7*c+64)*r<(n+1)*512) (rp:0<r) (rl:r<=512):Cut S M:=by
  apply offsetCut η rfl rfl uASR T dt f (hD η dt) ep 7 63 c n r M
    (by decide) (by decide) l h rp rl _ (by omega)
  rw[du];exact high
 by_cases c5120:y<=5120
 ·exact ⟨1106,go 1106 104 507 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c5632:y<=5632
 ·exact ⟨1289,go 1289 111 507 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c6144:y<=6144
 ·exact ⟨1485,go 1485 116 499 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c6656:y<=6656
 ·exact ⟨1697,go 1697 124 503 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c7168:y<=7168
 ·exact ⟨1919,go 1919 132 508 (by omega) (by omega) (by decide) (by decide),by omega⟩
 by_cases c7680:y<=7680
 ·exact ⟨2157,go 2157 137 501 (by omega) (by omega) (by decide) (by decide),by omega⟩
 exact ⟨2409,go 2409 145 505 (by omega) (by omega) (by decide) (by decide),by omega⟩
def Shape (z y m d:ℤ):Prop:=
 y<=4608 \/ 12032<=y \/ 1000*m<=899376+194*y-68*z+52*d \/
 (4096<=d /\ 10752<=y) \/ (4096<=d /\ 10240<=y /\ 4*z+8192<=y)
theorem pass (f:Frame S 512 4096 Hi Lo p)
 (z y m d:ℤ) (ze:z=128*S.e.natDegree) (ye:y=S.U.natDegree)
 (early:256<=d) (premium:512∣S.U.natDegree->512<=d)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=512\/k=4096->4*z+k<=y->
   (∀i,512*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 Shape z y m d:=by
 have tt:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 by_cases small:y<=4608
 ·exact .inl small
 by_cases tall:12032<=y
 ·exact .inr (.inl tall)
 have hit {t r:ℕ} (thy:S.U.natDegree=512*S.e.natDegree+t)
    (rd:(r:ℤ)<=d) (hy:Hit S S.U.natDegree t r):Shape z y m d:=by
  obtain ⟨M,ht,hm⟩:=hy
  have:=bound M ht
  exact .inr (.inr (.inl (by omega)))
 have norm:=axisHi η f (c:=S.U.natDegree/512) (by omega)
 have axes0 {t:ℕ} (ht:S.U.natDegree=512*S.e.natDegree+t):
    Axis S 0 512 0 (512*S.e.natDegree) t:=
   (f.axes (c:=_) rfl ht le_rfl).2
 by_cases b:S.U.natDegree=512*S.e.natDegree+256
 ·apply hit (r:=256) b early
  exact uCM9 f.len norm (axes0 b) (by omega) (by omega) (by omega) (by omega) (by omega)
 have dp:S.U.natDegree=512*p.natDegree:=by omega
 have cd:512<=d:=premium (by omega)
 have more {t:ℕ} (g:Grant S t) (ht:512*S.e.natDegree+4096+t<=S.U.natDegree \/
   512*S.e.natDegree+4096=S.U.natDegree/\t<=128):4096<=d:=by
  apply reb 4096 (.inr rfl) (by omega)
  intro i
  have:=g i
  omega
 have base {t:ℕ} (hb:S.U.natDegree=512*S.e.natDegree+t) (norm0:¬2048∣t\/t=10240):Shape z y m d:=by
  apply hit (r:=512) hb cd
  exact gridplain f.len norm (axes0 hb) (by omega) (by omega) (by omega) (by omega) (by omega) norm0 (by omega) (by omega)
 let T:=S.U.natDegree-512*S.e.natDegree
 have bt:S.U.natDegree=512*S.e.natDegree+T:=by unfold T;omega
 by_cases nor:¬2048∣T\/T=10240
 ·exact base bt nor
 have kinds:T=2048 \/ T=4096 \/ T=6144 \/ T=8192:=by omega
 rcases kinds with t|t|t|t <;> rw[t] at bt
 ·by_cases large:9216<=S.U.natDegree
  ·exact hit (r:=512) bt cd (uCM8 f.len norm (axes0 bt) (by omega) (by omega) large (by omega) (by omega))
  apply hit (r:=512) bt cd
  rcases split η f 0 (.inl rfl) (by omega) with ⟨a,hh⟩|⟨q,dq,hq⟩
  ·have v:=edgeAxis η f 0 a hh (S.U.natDegree/512) (by omega)
   exact uCM5 f.len norm v (by omega) (by omega) (by omega) (by omega) (by omega)
  have one:=onePack η f (c:=S.e.natDegree+0) (by omega)
  by_cases big:8704<=S.U.natDegree
  ·exact gridadjust f.len (axT η f dq one hq) (axes0 bt) (by omega) (by omega) big (by omega) (by omega)
  exact narrowCut η f dq one hq (by omega) _ _ rfl (by omega) (by omega) (by omega) (by omega) (by omega)
 ·rcases split η f 4 (.inr (.inl rfl)) (by omega) with ⟨a,hh⟩|⟨q,dq,hq⟩
  ·have v:=edgeAxis η f 1 a hh (S.U.natDegree/512) (by omega)
   exact hit (r:=512) bt cd (uCM6 f.len norm v (by omega) (by omega) (by omega) (by omega) (by omega))
  have one:=onePack η f (c:=S.e.natDegree+4) (by omega)
  by_cases big:S.U.natDegree<=8192
  ·exact hit (r:=512) bt cd (narrowCut η f dq one hq (by omega) _ _ rfl (by omega) big (by omega) (by omega) (by omega))
  have ax:=axT η f dq one hq
  obtain ⟨v,vl,vh,vs,va,vg⟩:=single η f dq one hq bt
  by_cases sm:v=128
  ·subst v
   have hm:=more vg (.inr ⟨bt.symm,le_rfl⟩)
   by_cases lt:10752<=y
   ·exact .inr (.inr (.inr (.inl ⟨hm,lt⟩)))
   exact hit (r:=4096) bt hm (uCNB f.len ax va (by omega) (by omega) (by omega) (by omega) (by omega))
  exact hit (r:=512) bt cd (uCNC f.len ax va (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
 ·apply hit (r:=512) bt cd
  by_cases wide:S.U.natDegree=6144\/8704<=S.U.natDegree
  ·exact uCNA f.len norm (axes0 bt) (by omega) (by omega) (by omega) (by omega) (by omega) wide
  rcases split η f 8 (.inr (.inr rfl)) (by omega) with ⟨a,hh⟩|⟨q,dq,hq⟩
  ·have v:=edgeAxis η f 2 a hh (S.U.natDegree/512) (by omega)
   exact uCM7 f.len norm v (by omega) (by omega) (by omega) (by omega) (by omega)
  exact narrowCut η f dq (onePack η f (by omega)) hq (by omega) _ _ rfl (by omega) (by omega) (by omega) (by omega) (by omega)
 ·obtain ⟨a0,a1⟩:=highPack η f (c:=S.U.natDegree/512) (by omega)
  obtain ⟨v,vl,vh,vn,vs,va,vg⟩:=double η f a0 a1 bt
  by_cases sm:v<4096
  ·have hm:=more vg (.inl (by omega))
   by_cases lt:10240<=y
   ·exact .inr (.inr (.inr (.inr ⟨hm,lt,by omega⟩)))
   exact hit (r:=4096) bt hm (uCM3 f.len norm va (by omega) (by omega) (by omega) (by omega) (by omega) ⟨vl,sm,vs⟩)
  exact hit (r:=512) bt cd (uCM4 f.len norm va (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
end
end ProximityPrize.SubmissionBinaryLower.ucG.uxY
end
