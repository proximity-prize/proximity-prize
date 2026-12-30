import ProximityPrize.SubmissionBinaryLower.TFrame70
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1500000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
structure ueU where
 k:ℤ
 r:ℤ
 e:ℤ
 w:ℤ
 g:ℤ
 i:ℤ
 v:ℤ
 d:ℤ
 m:ℤ
namespace ueU
def vZ (a:ueU) (db dp:ℤ):ℤ:=(2*a.k+a.r-a.w)*db+(a.k+a.r)*dp
def value (a:ueU) (k r e w g i v d:ℤ):ℤ:=
 a.k*k+a.r*r+a.e*e+a.w*w+a.g*g+a.i*i+a.v*v+a.d*d+a.m*(if 0<g then e else 0)
def AJK (a:ueU) (j l:ℕ):Prop:=
 0<=a.d/\ 0<=a.r+a.w/\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 ->(i=1 \/v=1) ->e=0) ->
  (g=0 ->r=1 ->w=1 ->k<=1) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)
end ueU
theorem SlR {kind:ZR} {s:lI} {j l:ℕ} (q:ueU) (rate:q.AJK j l) (hl:1<=l) {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  (fj:l+3<=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (node:s.Np=0 ->(kind.lowAllowance=1 \/kind.threeCredit=1) ->s.RE=0)
  (WW:s.Np=0 ->2*s.Xq+s.RE=1 ->
    s.Np-s.W4=1 ->s.tE<=1)
  (Wu:0<s.Np ->s.ABa<s.Np ->
    0<s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE) ->
    u=0/\ n-n%2<=D/\ min (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)) s.BQj<=(2:ℤ)^l*n):
  q.vZ db dp<=q.value s.tE (2*s.Xq+s.RE)
  s.RE (s.Np-s.W4) s.Np kind.lowAllowance
  kind.threeCredit ((2:ℤ)^l*D):=by
 have ord:=ft.ord
 obtain ⟨hd,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.vZ,mul_zero,add_zero] using cost ft node WW
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0<=D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold ueU.vZ ueU.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega:¬ 0<s.Np)]
  linear_combination plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have WU:0<s.Np ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have fs:=EgW (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.Awx pr.BFv WU pr.AmB
   (OB ord) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=Wu gp cg (OB lf)
   unfold lI.BQj at hn
   clear * - hn
   omega)
 have h:=cost fr ns sh
 have extra:=mul_nonneg hp (show 0<=dt-dt%2 by have:=raw.pos;omega)
 rw[raw.three]
 unfold ueU.value at h ⊢
 unfold ueU.vZ
 linear_combination h+extra
namespace ueU
def Afq (a:ueU) (p:ℤ) (j l:ℕ):Prop:=
 0<=a.d/\ 0<=p/\ 4*p<=a.r+a.w/\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0 ->(i=1 \/v=1) ->e=0) ->
  (g=0 ->r=1 ->w=1 ->k<=1) ->
  ∀ O7:ℤ,0<=O7 ->8*k-4*w-34-31*i<=O7 ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*O7
end ueU
theorem SlS {kind:ZR} {s:lI} {j l:ℕ} (q:ueU) (p:ℤ) (rate:q.Afq p j l) (hl:1<=l) {db dp dt b u n D:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  {O7:ℤ} (pos:0<=O7)
  (floor:8*(s.tE-2*db-dp)-4*(s.Np-s.W4+db)-34-31*kind.lowAllowance<=O7)
  (fj:l+3<=j) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (node:s.Np=0 ->(kind.lowAllowance=1 \/kind.threeCredit=1) ->s.RE=0)
  (WW:s.Np=0 ->2*s.Xq+s.RE=1 ->
    s.Np-s.W4=1 ->s.tE<=1)
  (Wu:0<s.Np ->s.ABa<s.Np ->
    0<s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE) ->
    u=0/\ n-n%2<=D/\ min (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)) s.BQj<=(2:ℤ)^l*n):
  q.vZ db dp<=q.value s.tE (2*s.Xq+s.RE)
  s.RE (s.Np-s.W4) s.Np kind.lowAllowance
  kind.threeCredit ((2:ℤ)^l*D)+p*O7:=by
 have ord:=ft.ord
 obtain ⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .simpa only[ueU.vZ,mul_zero,add_zero] using cost ft node WW O7 pos (by simpa using floor)
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0<=D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold ueU.vZ ueU.value
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega:¬ 0<s.Np)]
  linear_combination mul_nonneg hp0 pos+plus-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=raw.normalize pr
 have WU:0<s.Np ->s.kU=0:=by
  intro h
  exact pr.A3N.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind<;>decide) (by simp)
 have cc:0<=kind.lowAllowance:=by cases kind<;>decide
 have fs:=EgW (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.Awx pr.BFv WU pr.AmB
   (OB ord) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=Wu gp cg (OB lf)
   unfold lI.BQj at hn
   clear * - hn
   omega)
 have adj:0<=dt-dt%2:=by have:=raw.pos;omega
 have h:=cost fr ns sh (O7+4*(dt-dt%2)) (by omega) (OB floor)
 have extra:=mul_nonneg (sub_nonneg.mpr hp) adj
 rw[raw.three]
 unfold ueU.value at h ⊢
 unfold ueU.vZ
 linear_combination h+extra
end ProximityPrize.SubmissionBinaryLower.T60
