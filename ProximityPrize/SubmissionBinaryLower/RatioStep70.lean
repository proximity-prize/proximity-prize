import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.RatioCost70
import ProximityPrize.SubmissionBinaryLower.Mid72
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem SiO {kind:ZR} {s:lI} {db dp dt b u n D y:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (bz:kind=.zero ->b=0) (dbn:0<=db)
  (tw:(s.RE+u)%4<=1) (yl: -2*((s.RE+u)%2)<=y)
  (ny:u=0 ->0<n ->0<s.Np ->n-n%2<=D/\ D-8<=y/\
    (s.Np-2*s.RE<=y \/2*D-s.Np+2*s.RE<=y))
  (no:0<s.Np ->kind.lowAllowance<=s.RE)
  (mid:AZh kind.lowAllowance kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading)
  (AA0:∀ c:ℤ,4*c<=s.leading ->2*c<=s.middle+kind.lowAllowance ->
    0<s.Np ->2*s.Xq+s.RE+kind.lowAllowance<2*s.Np+3*c ->
    s.Np-s.W4+(2*s.Xq+s.RE)<s.leading+2*s.Np ->
    u=0/\ 0<n/\ (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)<=n \/
      2*s.Np+3*c-(2*s.Xq+s.RE)-kind.lowAllowance<=2*n)):
  let k:=s.tE
  let e:=s.RE
  let r:=2*s.Xq+e
  let g:=s.Np
  let w:=g-s.W4
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  8700*db+4850*dp<=3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D+914*y/\
  0<=2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)<=s.leading:=OB an
 have hk:2*(0:ℤ)<=s.tE+kind.lowAllowance:=OB ki
 have hw:3*(0:ℤ)<=2*s.tE-(s.Np-s.W4)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=OB si
 have hr:3*(0:ℤ)<=2*s.Xq+s.RE+kind.lowAllowance:=by clear * - rn ii;omega
 refine ⟨?_,Sig ft tw yl ny no ha hk hw hr (.inl rfl)⟩
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have cb:=pr.Avg
  have p:=M3K ft tw yl ny no ha (by decide) (OB hk) hw hr (.inl rfl) mid
    (AA0 0 ha (OB cb))
  simpa only [mul_zero,add_zero] using p
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have ord:=ft.ord
  have zd:=ft.zd
  norm_num at ord zd
  have hu:u%2=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  have bi:=ft.st.bi
  have lo:=raw.low
  have three:=raw.three
  have gg:=raw.noG
  clear * - hu hd k r w e gg lo three bi dbn an yl
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cr:3*dt<=2*s.Xq+s.RE+kind.lowAllowance:=by
  have cb:=raw.b
  have a:=pr.A0I
  have b1:=pr.A1c
  have c:=pr.Zd
  have cp:=pr.A1b
  have q:=pr.AmH
  clear * - ca cb a b1 c cp q ii
  omega
 have ch:=raw.pos
 have cb:=raw.b
 have p:=M3K ft tw yl ny no (c:=dt) (OB ca)
   (OB ch) ck (OB so) cr (.inr raw.three) mid
   (AA0 dt (OB ca) (OB cb))
 clear * - p
 omega
end ProximityPrize.SubmissionBinaryLower.T60
