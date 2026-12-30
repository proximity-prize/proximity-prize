import ProximityPrize.SubmissionBinaryLower.FlatCost72
import ProximityPrize.SubmissionBinaryLower.RatioStep70
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem SEO {kind:ZR} {s:lI} {db dp dt b u n D d χ:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (bz:kind=.zero ->b=0) (dbn:0<=db)
  (tw:(s.RE+u)%8<=1)
  (nd:u=0 ->0<n ->0<s.Np ->n-n%2<=D/\ (D+s.RE<=0 \/8∣D+2*s.RE))
  (no:0<s.Np ->kind.lowAllowance<=s.RE)
  (mid:AZh kind.lowAllowance kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading)
  (AA0:∀ c:ℤ,4*c<=s.leading ->2*c<=s.middle+kind.lowAllowance ->
    0<s.Np ->2*s.Xq+s.RE+kind.lowAllowance<2*s.Np+3*c ->
    s.Np-s.W4+(2*s.Xq+s.RE)<s.leading+2*s.Np ->
    u=0/\ 0<n/\ (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)<=n \/
      2*s.Np+3*c-(2*s.Xq+s.RE)-kind.lowAllowance<=2*n))
  (KX: let j:=(s.Np-s.kU)/32
       2229*(j-j%2+2*(s.kU/32))-200*((s.RE+u)%8)<=d)
  (Wu:u=0 ->0<n ->0<s.Np ->(n+s.RE)%8<=1/\
    (let j:=(s.Np-s.kU)/32
     let t:=(n+s.RE)/8
     2229*(j-j%2+2*(s.kU/32))+800*(t-t%2)-200*s.RE<=d))
  (AbA:ush kind.lowAllowance (2*s.Xq+s.RE) s.RE
    (s.Np-s.W4) s.Np s.leading s.kU u D χ)
  (FzQ:s.ABa=0 ->0<=χ):
  let k:=s.tE
  let e:=s.RE
  let r:=2*s.Xq+e
  let g:=s.Np
  let w:=g-s.W4
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  1676*db+985*dp-24*dt<=522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 dsimp only
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)<=s.leading:=OB an
 have hk:2*(0:ℤ)<=s.tE+kind.lowAllowance:=OB ki
 have hw:3*(0:ℤ)<=2*s.tE-(s.Np-s.W4)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=OB si
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have cb:=pr.Avg
  have ne:=AA0 0 ha (OB cb)
  have p:=MxX ft tw nd no (c:=0) (OB ha) (by decide)
     (OB hk) (OB hw) (OB rn) (.inl rfl) mid ne KX Wu AbA
  clear * - p
  omega
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have ou:=ft.ord
  have zd:=ft.zd
  have zn:=ft.zn
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have bi:=ft.st.bi
  have cx:=raw.AFX
  have cf:=pr.umD
  have de:=pr.AmH
  have chi:=FzQ (by clear * - cx cf de e r;omega)
  have bound:0<=d:=by
   dsimp only at KX
   clear * - ou k r w e zd zn gg KX
   omega
  clear * - ou k r w e zd zn hd gg lo three chi bound
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt<=2*s.Xq+s.RE:=by
  have a:=pr.A0I
  have b1:=pr.A1c
  have c:=pr.Zd
  have cp:=pr.A1b
  have q:=pr.AmH
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! KG
  have ni:kind.lowAllowance=1:=by clear * - KG ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.D1V kn
  have sy:=pr.BO2 kn
  have low:=pr.DZf
  have zn:=pr.BFv
  have fd:=pr.AmB
  clear * - KG ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy<;>omega
 have ne:=AA0 dt (OB ca) (OB cb)
 have p:=MxX ft tw nd no (c:=dt) ca (OB ch)
   ck (OB so) cr (.inr raw.three) mid ne KX Wu AbA
 clear * - p
 omega
open ucl
set_option maxHeartbeats 3500000
theorem O5S {kind:ZR} {s:lI} {db dp dt b u n D AHl AHT χ:ℤ}
  (pr:AIk kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading s.kU u n D)
  (bz:kind=.zero ->b=0) (dbn:0<=db)
  (tw:(s.RE+u)%8<=1)
  (nd:u=0 ->0<n ->0<s.Np ->n-n%2<=D/\ (D+s.RE<=0 \/8∣D+2*s.RE))
  (no:0<s.Np ->kind.lowAllowance<=s.RE)
  (OJ:s.Np=0 ->s.Np-s.W4<=0 \/1<=kind.lowAllowance \/2<=s.leading)
  (src:s.Np=0 ->s.RE=1 ->kind.lowAllowance+kind.threeCredit=0)
  (mid:AZh kind.lowAllowance kind.threeCredit s.tE
    (2*s.Xq+s.RE) s.RE (s.Np-s.W4)
    s.Np s.leading)
  (AA0:∀ c:ℤ,4*c<=s.leading ->2*c<=s.middle+kind.lowAllowance ->
    0<s.Np ->2*s.Xq+s.RE+kind.lowAllowance<2*s.Np+3*c ->
    s.Np-s.W4+(2*s.Xq+s.RE)<s.leading+2*s.Np ->
    u=0/\ 0<n/\ (s.leading+2*s.Np-(s.Np-s.W4)-
      (2*s.Xq+s.RE)<=n \/
      2*s.Np+3*c-(2*s.Xq+s.RE)-kind.lowAllowance<=2*n))
  (As3:let j:=(s.Np-s.kU)/32
       j-j%2+2*(s.kU/32)<=AHl)
  (AyZ:-2*((s.RE+u)%8)<=AHT)
  (Wu:u=0 ->0<n ->0<s.Np ->(n+s.RE)%8<=1/\
    8*((n+s.RE)/8-((n+s.RE)/8)%2)-2*s.RE<=AHT)
  (AbA:Eul kind.lowAllowance (2*s.Xq+s.RE) s.RE
    (s.Np-s.W4) s.Np s.leading s.kU u D χ s.middle)
  (FzQ:s.ABa=0 ->0<=χ) (EzN:-(u%2)<=D):
  let k:=s.tE
  let e:=s.RE
  let r:=2*s.Xq+e
  let g:=s.Np
  let w:=g-s.W4
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  0<=(7)*k+(14)*r+(-7)*e+(-16)*w+(-6)*g+(32)*i+(22)*b+(-32)*v+(7)*D+(5)*χ+(196)*AHl+(13)*s.kU+(6)*db+(-4)*dp+(-10)*dt+(13)*(2*r-s.middle):=by
 dsimp only
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)<=s.leading:=OB an
 have hk:2*(0:ℤ)<=s.tE+kind.lowAllowance:=OB ki
 have hw:3*(0:ℤ)<=2*s.tE-(s.Np-s.W4)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=OB si
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 .have cb:=pr.Avg
  have ne:=AA0 0 ha (OB cb)
  have p:=LYp ft tw nd no OJ src (c:=0) (OB ha) (by decide)
     (OB hk) (OB hw) (OB rn) (.inl rfl) mid ne As3 AyZ Wu AbA
  clear * - p
  omega
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have ou:=ft.ord
  have zd:=ft.zd
  have zn:=ft.zn
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have bi:=ft.st.bi
  have cx:=raw.AFX
  have cf:=pr.umD
  have de:=pr.AmH
  have chi:=FzQ (by clear * - cx cf de e r;omega)
  have bb:=ft.st.bn
  have aux:0<=AHl/\0<=AHT/\0<=D:=by
   dsimp only at As3
   clear * - ou k r w e zd zn gg As3 AyZ EzN
   omega
  have mm:=raw.middle
  clear * - ou k r w e zd zn hd gg lo three chi aux dbn an bi bb mm
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt<=2*s.Xq+s.RE:=by
  have a:=pr.A0I
  have b1:=pr.A1c
  have c:=pr.Zd
  have cp:=pr.A1b
  have q:=pr.AmH
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! KG
  have ni:kind.lowAllowance=1:=by clear * - KG ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.D1V kn
  have sy:=pr.BO2 kn
  have low:=pr.DZf
  have zn:=pr.BFv
  have fd:=pr.AmB
  clear * - KG ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy<;>omega
 have ne:=AA0 dt (OB ca) (OB cb)
 have p:=LYp ft tw nd no OJ src (c:=dt) ca (OB ch)
   ck (OB so) cr (.inr raw.three) mid ne As3 AyZ Wu AbA
 clear * - p
 omega
end ProximityPrize.SubmissionBinaryLower.T60
