import ProximityPrize.SubmissionBinaryLower.ProbeAxes72
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.DE.uxY
open umB
variable {F:Type} [Field F] [CharP F 2]{S:Source F}
def Hit(S:Source F)(y t h:ℕ):Prop:=
 ∃ M:ℕ,Pb S M/\1000*M<=899376+177*y+17*t+52*h
variable {a b c d g y v:ℕ}
private lemma A{T U m n k:ℕ}(r:k<T)(s:k<U)
 (f:∀ i:Fin (m+1),∀j:Fin (n+1),
  (i.val=0/\j.val=0)\/i.val*T+k< j.val*U\/j.val*U+k< i.val*T)
 (i e:Fin (m+1))(j d:Fin (n+1))(x h:Fin (k+1))(g:i.val<=e.val)
 (q:i.val*T+j.val*U+x.val=e.val*T+d.val*U+h.val):
 i=e/\j=d/\x=h:=by
 by_cases l:d.val<=j.val
 ·have b:=f ⟨e.val-i.val,by omega⟩ ⟨j.val-d.val,by omega⟩
  dsimp only at b
  have a:=Nat.mul_le_mul_right T g
  have c:=Nat.mul_le_mul_right U l
  rw[Nat.sub_mul,Nat.sub_mul] at b
  have o:i=e:=Fin.ext oT
  have p:j=d:=Fin.ext oT
  subst e d
  exact⟨rfl,rfl,Fin.ext oT⟩
 have a:=Nat.mul_le_mul_right T g
 have c:=Nat.mul_le_mul_right U (show j.val+1<=d.val by omega)
 rw[Nat.add_mul,one_mul] at c
 omega
private lemma z{T U m n k r M:ℕ}(u:abG S 1 0 c 0 T)(w:abG S a b d g U)
 (p:k<T)(q:k<U)
 (o:∀ i:Fin (m+1),∀j:Fin (n+1),
  (i.val=0/\j.val=0)\/i.val*T+k< j.val*U\/j.val*U+k< i.val*T)
 (t:0<r)(s:r<=S.ℓ)
 (f:m*T+n*(g+U)+k<(M+1)*r)
 (e:(m*c+n*d+k+1)*r<(m+1)*(n+1)*(k+1)):Pb S M:=by
 apply FU u w (flat S) m n 0 k r M t s _ (by simpa using f) (by simpa using e)
 rintro⟨i,j,l,x⟩ ⟨i',j',l',x'⟩ eq
 simp only[mul_zero,add_zero] at eq
 obtain h|h:=le_total i.val i'.val
 ·obtain⟨rfl,rfl,rfl⟩:=A p q o i i' j j' x x' h eq
  rw[show l=l' from Fin.ext oT]
 ·obtain⟨rfl,rfl,rfl⟩:=A p q o i' i j' j x' x h eq.symm
  rw[show l=l' from Fin.ext oT]
lemma lVQ(e:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b 0 g 256)
 (f:512*c+0<=y)(h:g<=(y-256))
 (k:4864<=y)(j:y<=11520)(dy:512∣y-256):
 Hit S y 256 256:=by
 by_cases d:y<=9984
 ·refine⟨1772,?_,by omega⟩
  exact ad1 u w 14 15 255 117 _ 4 1 rfl rfl oQ oQ oQ oT oT oT
 refine⟨2760,?_,by omega⟩
 exact ad1 u w 8 6 255 37 _ 4 1 rfl rfl oQ oQ oQ oT oT oT
lemma iGc(h:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b 0 g v)
 (j:512*c+0<=y)(o:g<=(y-v))
 (q:5120<=y)(p:y<=11776)(dy:512∣y)(e:¬2048∣v\/v=10240)(l:512∣v)(s:v<=y):
 Hit S y v 512:=by
 have f:v=512\/v=1024\/v=1536\/v=2560\/v=3072\/v=3584\/v=4608\/v=5120\/v=5632\/v=6656\/v=7168\/v=7680\/v=8704\/v=9216\/v=9728\/v=10240\/v=10752\/v=11264\/v=11776:=by omega
 rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·by_cases d:y<=11264
  ·refine⟨1828,?_,by omega⟩
   exact ad1 u w 15 7 511 77 _ 3 1 rfl rfl oQ oQ oQ oT oT oT
  refine⟨2964,?_,by omega⟩
  exact ad1 u w 5 3 511 19 _ 3 1 rfl rfl oQ oQ oQ oT oT oT
 ·by_cases d:y<=9728
  ·refine⟨1832,?_,by omega⟩
   exact ad1 u w 15 3 1023 50 _ 2 1 rfl rfl oQ oQ oQ oT oT oT
  refine⟨2706,?_,by omega⟩
  exact ad1 u w 5 3 1023 21 _ 2 1 rfl rfl oQ oQ oQ oT oT oT
 ·by_cases d:y<=11264
  ·refine⟨1847,?_,by omega⟩
   exact ad1 u w 14 7 511 74 _ 3 3 rfl rfl oQ oQ oQ oT oT oT
  refine⟨2815,?_,by omega⟩
  exact z (m:=5) (n:=2) (k:=1023) (r:=16) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨1865,?_,by omega⟩
  exact ad1 u w 18 7 511 84 _ 3 5 rfl rfl oQ oQ oQ oT oT oT
 ·by_cases d:y<=10240
  ·refine⟨1877,?_,by omega⟩
   exact ad1 u w 17 3 1023 54 _ 2 3 rfl rfl oQ oQ oQ oT oT oT
  refine⟨2815,?_,by omega⟩
  exact ad1 u w 5 2 1023 16 _ 2 3 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨1879,?_,by omega⟩
  exact ad1 u w 16 7 511 79 _ 3 7 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨1899,?_,by omega⟩
  exact ad1 u w 15 7 511 76 _ 3 9 rfl rfl oQ oQ oQ oT oT oT
 ·by_cases d:y<=10240
  ·refine⟨1895,?_,by omega⟩
   exact ad1 u w 14 3 1023 47 _ 2 5 rfl rfl oQ oQ oQ oT oT oT
  refine⟨2815,?_,by omega⟩
  exact ad1 u w 5 2 1023 16 _ 2 5 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨1995,?_,by omega⟩
  exact z (m:=10) (n:=8) (k:=511) (r:=68) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨2204,?_,by omega⟩
  exact ad1 u w 9 6 511 49 _ 3 13 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2283,?_,by omega⟩
  exact z (m:=6) (n:=5) (k:=1023) (r:=37) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨2363,?_,by omega⟩
  exact ad1 u w 8 5 511 39 _ 3 15 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2542,?_,by omega⟩
  exact ad1 u w 7 4 511 30 _ 3 17 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2706,?_,by omega⟩
  exact ad1 u w 5 3 1023 21 _ 2 9 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2706,?_,by omega⟩
  exact z (m:=5) (n:=3) (k:=1023) (r:=21) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨2829,?_,by omega⟩
  exact z (m:=4) (n:=3) (k:=2047) (r:=19) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨2962,?_,by omega⟩
  exact z (m:=4) (n:=2) (k:=1535) (r:=14) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨2815,?_,by omega⟩
  exact ad1 u w 5 2 1023 16 _ 2 11 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨3181,?_,by omega⟩
  exact ad1 u w 5 2 511 14 _ 3 23 rfl rfl oQ oQ oQ oT oT oT
lemma lVP(f:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b 0 g 2048)
 (h:512*c+0<=y)(j:g<=(y-2048))
 (l:9216<=y)(k:y<=11776)(dy:512∣y):
 Hit S y 2048 512:=by
 by_cases d:y<=9216
 ·refine⟨2580,?_,by omega⟩
  exact ad1 u w 13 1 2047 25 _ 1 1 rfl rfl oQ oQ oQ oT oT oT
 by_cases e:y<=10240
 ·refine⟨2662,?_,by omega⟩
  exact ad1 u w 10 1 2047 20 _ 1 1 rfl rfl oQ oQ oQ oT oT oT
 refine⟨2815,?_,by omega⟩
 exact ad1 u w 9 1 2047 18 _ 1 1 rfl rfl oQ oQ oQ oT oT oT
lemma lWN(h:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b 0 g 6144)
 (j:512*c+0<=y)(l:g<=(y-6144))
 (p:6144<=y)(o:y<=11776)(dy:512∣y)(q:y=6144\/8704<=y):
 Hit S y 6144 512:=by
 by_cases d:y<=6144
 ·refine⟨2117,?_,by omega⟩
  exact z (m:=2) (n:=39) (k:=2047) (r:=118) u w oQ oQ oQ oQ oT oT oT
 by_cases e:y<=8704
 ·refine⟨2559,?_,by omega⟩
  exact ad1 u w 13 1 2047 25 _ 1 3 rfl rfl oQ oQ oQ oT oT oT
 by_cases f:y<=9728
 ·refine⟨2636,?_,by omega⟩
  exact ad1 u w 10 1 2047 20 _ 1 3 rfl rfl oQ oQ oQ oT oT oT
 refine⟨2815,?_,by omega⟩
 exact ad1 u w 9 1 2047 18 _ 1 3 rfl rfl oQ oQ oQ oT oT oT
lemma izt(d:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b 0 g 2048)
 (e:512*c+2048<=y)(f:g<=(y-2048))
 (j:8704<=y)(h:y<=8704)(dy:512∣y):
 Hit S y 2048 512:=by
 refine⟨2495,?_,by omega⟩
 exact ad1 u w 12 1 2047 24 _ 1 1 rfl rfl oQ oQ oQ oT oT oT
lemma lVK(f:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b (2*c) g v)
 (h:512*c+0<=y)(j:g<=(y-8192))
 (o:8192<=y)(l:y<=9728)(dy:512∣y)(p:64<=v/\v<4096/\(512∣v\/v=64\/v=128\/v=256)):
 Hit S y 8192 4096:=by
 have d:v=64\/v=128\/v=256\/v=512\/v=1024\/v=1536\/v=2048\/v=2560\/v=3072\/v=3584:=by omega
 rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·by_cases e:y<=9216
  ·refine⟨2623,?_,by omega⟩
   exact ad1 u w 1 1 63 2 _ 6 1 rfl rfl oQ oQ oQ oT oT oT
  refine⟨2879,?_,by omega⟩
  exact ad1 u w 1 1 63 2 _ 6 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2517,?_,by omega⟩
  exact ad1 u w 1 2 127 3 _ 5 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2047,?_,by omega⟩
  exact ad1 u w 1 1 255 3 _ 4 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2218,?_,by omega⟩
  exact ad1 u w 1 1 511 3 _ 3 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2559,?_,by omega⟩
  exact ad1 u w 1 1 1023 3 _ 2 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2252,?_,by omega⟩
  exact z (m:=1) (n:=2) (k:=1023) (r:=5) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨2559,?_,by omega⟩
  exact ad1 u w 3 1 2047 7 _ 1 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2662,?_,by omega⟩
  exact z (m:=1) (n:=2) (k:=1023) (r:=5) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨2303,?_,by omega⟩
  exact ad1 u w 2 2 1023 8 _ 2 3 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2559,?_,by omega⟩
  exact ad1 u w 3 2 511 9 _ 3 7 rfl rfl oQ oQ oQ oT oT oT
lemma lVL(h:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b (2*c) g v)
 (j:512*c+0<=y)(l:g<=(y-8192))
 (p:8192<=y)(o:y<=11776)(dy:512∣y)(q:4096<v/\v<8192/\512∣v):
 Hit S y 8192 512:=by
 have d:v=4608\/v=5120\/v=5632\/v=6144\/v=6656\/v=7168\/v=7680:=by omega
 rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·refine⟨2505,?_,by omega⟩
  exact ad1 u w 9 4 511 28 _ 3 9 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2506,?_,by omega⟩
  exact ad1 u w 5 3 1023 19 _ 2 5 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2486,?_,by omega⟩
  exact z (m:=8) (n:=2) (k:=1023) (r:=21) u w oQ oQ oQ oQ oT oT oT
 ·by_cases e:y<=8704
  ·refine⟨2483,?_,by omega⟩
   exact ad1 u w 10 1 2047 20 _ 1 3 rfl rfl oQ oQ oQ oT oT oT
  by_cases f:y<=11264
  ·refine⟨2681,?_,by omega⟩
   exact ad1 u w 11 1 2047 21 _ 1 3 rfl rfl oQ oQ oQ oT oT oT
  refine⟨3128,?_,by omega⟩
  exact ad1 u w 4 1 2047 9 _ 1 3 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2498,?_,by omega⟩
  exact z (m:=10) (n:=2) (k:=1023) (r:=25) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨2446,?_,by omega⟩
  exact ad1 u w 8 3 1023 27 _ 2 7 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2483,?_,by omega⟩
  exact ad1 u w 17 7 511 60 _ 3 15 rfl rfl oQ oQ oQ oT oT oT
lemma lVM(e:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b (1*c) g 3072)
 (f:512*c+0<=y)(h:g<=2*(y-2048))
 (k:5120<=y)(j:y<=8704)(dy:512∣y):
 Hit S y 2048 512:=by
 by_cases d:y<=6656
 ·refine⟨1860,?_,by omega⟩
  exact ad1 u w 18 3 1023 60 _ 2 3 rfl rfl oQ oQ oQ oT oT oT
 refine⟨2218,?_,by omega⟩
 exact ad1 u w 17 3 1023 54 _ 2 3 rfl rfl oQ oQ oQ oT oT oT
lemma lVN(h:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b (2*c) g 7168)
 (j:512*c+0<=y)(k:g<=2*(y-4096))
 (m:5120<=y)(l:y<=11776)(dy:512∣y):
 Hit S y 4096 512:=by
 by_cases d:y<=6656
 ·refine⟨1901,?_,by omega⟩
  exact ad1 u w 20 3 1023 63 _ 2 7 rfl rfl oQ oQ oQ oT oT oT
 by_cases e:y<=8704
 ·refine⟨2262,?_,by omega⟩
  exact ad1 u w 22 3 1023 62 _ 2 7 rfl rfl oQ oQ oQ oT oT oT
 by_cases f:y<=10752
 ·refine⟨2611,?_,by omega⟩
  exact ad1 u w 23 3 1023 60 _ 2 7 rfl rfl oQ oQ oQ oT oT oT
 refine⟨2980,?_,by omega⟩
 exact ad1 u w 16 3 1023 45 _ 2 7 rfl rfl oQ oQ oQ oT oT oT
lemma lVO(e:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b (3*c) g 11264)
 (f:512*c+0<=y)(h:g<=2*(y-6144))
 (k:6144<=y)(j:y<=8192)(dy:512∣y):
 Hit S y 6144 512:=by
 by_cases d:y<=7680
 ·refine⟨2116,?_,by omega⟩
  exact ad1 u w 28 3 1023 75 _ 2 11 rfl rfl oQ oQ oQ oT oT oT
 refine⟨2468,?_,by omega⟩
 exact ad1 u w 12 3 1023 39 _ 2 11 rfl rfl oQ oQ oQ oT oT oT
lemma lWO(d:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b c g 128)
 (e:512*c+2048<=y)(f:g<=(y-4096))
 (j:8704<=y)(h:y<=10240)(dy:512∣y):
 Hit S y 4096 4096:=by
 refine⟨2720,?_,by omega⟩
 exact ad1 u w 35 27 127 115 _ 5 1 rfl rfl oQ oQ oQ oT oT oT
lemma lWP(f:S.ℓ=512)(u:abG S 1 0 c 0 4096)
 (w:abG S a b c g v)
 (h:512*c+2048<=y)(j:g<=(y-4096))
 (o:8704<=y)(l:y<=11776)(dy:512∣y)(p:256<=v/\v<4096/\(512∣v\/v=256)):
 Hit S y 4096 512:=by
 have d:v=256\/v=512\/v=1024\/v=1536\/v=2048\/v=2560\/v=3072\/v=3584:=by omega
 rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·refine⟨2511,?_,by omega⟩
  exact ad1 u w 11 6 255 37 _ 4 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2531,?_,by omega⟩
  exact ad1 u w 5 3 511 18 _ 3 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2380,?_,by omega⟩
  exact ad1 u w 5 3 1023 20 _ 2 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2446,?_,by omega⟩
  exact z (m:=6) (n:=2) (k:=1023) (r:=18) u w oQ oQ oQ oQ oT oT oT
 ·by_cases e:y<=10240
  ·refine⟨2525,?_,by omega⟩
   exact ad1 u w 16 1 2047 30 _ 1 1 rfl rfl oQ oQ oQ oT oT oT
  refine⟨2796,?_,by omega⟩
  exact ad1 u w 6 1 2047 13 _ 1 1 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2508,?_,by omega⟩
  exact z (m:=7) (n:=2) (k:=1023) (r:=20) u w oQ oQ oQ oQ oT oT oT
 ·refine⟨2515,?_,by omega⟩
  exact ad1 u w 6 3 1023 23 _ 2 3 rfl rfl oQ oQ oQ oT oT oT
 ·refine⟨2526,?_,by omega⟩
  exact ad1 u w 8 4 511 31 _ 3 7 rfl rfl oQ oQ oQ oT oT oT
