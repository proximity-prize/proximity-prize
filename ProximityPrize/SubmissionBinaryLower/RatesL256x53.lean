import ProximityPrize.SubmissionBinaryLower.Fork53
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rateA256_0x53:Rules53 .a 256 ⟨2095940322,1108124147,-1187660693,438234309,549313802,-736773220,-58858462,0,328303484,246605341,5279616,179638223,-511552212,157495400,29453560,0,26249209⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,ezr,erz,kwz,t,l,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ut,ur,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.q.ha,h.so,h.pay.pole.1,ur,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,az,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,re,h.pay.pole.1,un,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,re,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hr,re,ut,h.q.hc,rb,h.cz,h.q.hL,ez,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.so,h.pay.pole.1,ue,h.q.hc,cm,rb,h.q.hL,ez,ezr,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,rb,h.q.hL,ezr,kz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,her,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.cz,h.q.hL,ef,her,lf,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,her,t,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,ef,gr,her,lf,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hk,rv,l,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,hk,rv,l,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,lmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,g,y,s0,s1,s2]
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,rb,h.cz,hk,rv,hL,g,y,s0,s1,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,h.cz,hk,rv,y,s1,s11,s2,s21]
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,hL,y,s0,s1,s21]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pos,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pos,ut,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,high.eq,lm,la,lb,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s12]
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,high.eq,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (84) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.eq,lm,g,y,t,l,s0,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,hg,high.eq,hw,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uv,ue,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.eq,la,lb,cg,y]

theorem rateE256_0x53:EvenRules53 256 ⟨2220862146,1364488083,-1293901369,577004057,499021841,-830733160,-621667909,0,167428425,583560737,5306776,32287384,150,0,0,0,0⟩:=by
  constructor
  · intro k r e w a H c b v i p T u h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
    rcases cost with t|t|t
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,erz,t]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,h.q.hc,h.pay.floor,rb,erz,az,t]
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.2,h.q.hs,h.so,h.pay.pole.1,un,h.q.hc,h.pay.floor,erz,az,t]
  · intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,hg,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,re,h.so,un,h.q.hc,h.pay.floor,rb,hg,hw,s0]
  · intro k r e w a H G c b v i p T u h lev hb0 high
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s1|s1
      · rcases splitGap53 h.q.hp (by decide) (102) with s2|s2
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,la,s1,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,s1,s2]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · linarith only [lev,h.bi,h.q.he.1,h.pay.pole.1,un,cm,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s3]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,high.w5,s01,s1,s2,s31,s36]
        · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.so,un,h.q.hc,h.pay.floor,high.w5,lm,la,lb,s01,s1,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,high.w5,lm,la,s2,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.hs,h.so,h.pay.pole.1,un,cm,h.pay.floor,high.w5,lm,la,lb,s01,s1,s21]
    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s1|s1
      · rcases splitGap53 h.q.hp (by decide) (102) with s2|s2
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,la,s1,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,s1,s2]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · linarith only [lev,h.bi,h.q.hv.2,h.pay.pole.1,un,cm,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s3]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,un,cm,high.eq,high.w2,high.w5,s01,s1,s2,s3,s31]
        · linarith only [lev,h.q.hi,h.bi,h.so,un,h.q.hc,h.pay.floor,high.w2,high.w5,lm,la,lb,s01,s1,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,high.w5,lm,la,s2,s21]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,h.pay.floor,high.w2,high.w5,lm,la,lb,s01,s21]
    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s1|s1
      · rcases splitGap53 h.q.hp (by decide) (102) with s2|s2
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,un,h.q.hc,hg,high.eq,la,s0,s1,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,un,h.q.hc,high.w5,s0,s1,s2]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · rcases h.fix with s3|⟨s3,s31,s32⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.so,un,cm,ie,high.eq,high.w2,high.w5,s01,s1,s2,s3]
          · rcases splitGap53 h.q.hp (by decide) (85) with s4|s4
            · linarith only [lev,h.bi,un,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,lm,s01,s1,s2,s31,s4]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s5|s5
              · rcases splitGap53 h.q.hp (by decide) (86) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,un,cm,h.pay.floor,ie,high.eq,high.w5,lm,s01,s1,s2,s31,s6]
                · linarith only [lev,h.q.hi,h.bi,un,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,s01,s1,s2,s31,s6]
              · linarith only [lev,h.q.hi,h.bi,un,ya,cm,h.pay.floor,ie,high.w2,high.w5,lm,s01,s1,s2,s31,s5]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,un,h.q.hc,h.pay.floor,high.w2,high.w5,lm,la,lb,s1,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,un,h.pay.floor,high.w2,high.w5,lm,la,s0,s2,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,un,cm,h.pay.floor,high.w2,high.w5,lm,la,lb,s0,s21]
    · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s1|s1
      · rcases splitGap53 h.q.hp (by decide) (102) with s2|s2
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,hg,high.eq,la,s1,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,h.q.hc,high.w5,s1,s2]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · linarith only [lev,h.bi,h.q.hv.2,h.so,h.pay.pole.1,un,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,s01,s1,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.so,un,h.q.hc,h.pay.floor,high.w5,lm,la,lb,s01,s1,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,high.eq,high.w2,high.w5,lm,la,s2,s21]
        · linarith only [lev,h.bi,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,cm,h.pay.floor,high.w5,lm,la,lb,s01,s1,s21]

theorem rateF256_0x53:Rules53 .f 256 ⟨2080268052,1000616212,-1173802277,391599054,584407695,-725190262,-134164714,0,185755438,316859382,5280491,176378643,-429276719,150,29936764,0,10317661⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change ZeroP45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hr,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ut,ur,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,az,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,re,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.hr,ut,h.q.hc,rb,h.cz,h.q.hL,ez,ezr,erz,az,ar,t,y,s01]
    · have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
      rcases splitGap53 h.q.hp (by decide) (31) with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,low,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change FarP45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩
    · rcases fx (by have:=h.q.hH;omega) with x|x
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,her,y,x]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,h.q.hL,hg,her,lf,y,x]
    · rcases hp with a1|⟨a1,l⟩|a1
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,t,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,ef,gr,her,lf,a1,l,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,ef,gr,her,lf,a1,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,cm,h.cz,hk,rv,l,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,hk,rv,l,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,lmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,g,y,s0,s1,s2]
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,rb,h.cz,hk,rv,hL,g,y,s0,s1,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,h.cz,hk,rv,y,s1,s11,s2,s21]
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,hL,y,s0,s1,s21]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,ut,uv,ur,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,lb,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,lb,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,lb,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s12]
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,uv,uk,ur,ue,h.cz,h.q.hL,hg,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ut,uv,uk,ur,ue,h.cz,h.q.hL,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ut,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]

theorem rateG256_0x53:Rules53 .g 256 ⟨2026419947,868076161,-1133596006,368660136,573878317,-942538153,-236143794,0,39050815,1562914546,5223325,100800780,-307158952,39740637,29670603,3591724,19744614⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change Zero45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,erz,t,l,x,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s1|s1
        · rcases step53 p (1159) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s1,s2]
          · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pole.1,ut,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1,s2]
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s1]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,re,ut,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change Far45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,gr,y,s0]
    · rcases h.far1 hg fx t with x|x
      · rcases hf with s0|s0
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,h.cz,h.q.hL,hg,ie,ef,her,lf,y,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ef,gr,lf,y,x]
    · rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
      · have y2: -9*H≤yT:=by linarith only [z2,y]
        linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ef,gr,lf,y2,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,uv,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,hw,ef,gr,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,ie,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,h.q.hL,hs,rv,hX,lmu,y,g,s0]
        · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,g,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
      · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hs,rv,hL,hX,lmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,uk,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,lb,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · rcases splitGap53 h.q.hp (by decide) (115) with s0|s0
        · rcases step53 e 0 with s1|s1
          · linarith only [lev,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,la,y,t,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1]
        · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,la,g,y,t,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · rcases splitGap53 h.q.hp (by decide) (89) with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s22]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,ay,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s1,s2]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (85) with s1|s1
          · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1]
        · rcases splitGap53 h.q.hp (by decide) (85) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,h.q.hX,ie,high.eq,high.w2,lm,g,y,t,l,s01,s1,s2]
            · linarith only [lev,h.bi,h.q.ha,h.pay.pos,ut,av,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s01,s2]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
              · rcases step53 a (2) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w5,g,y,t,l,s0,s01,s1,s4]
                · rcases splitGap53 h.q.hp (by decide) (86) with s5|s5
                  · linarith only [lev,h.bi,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s2,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01,s5]
              · linarith only [lev,h.q.hi,h.bi,ut,ya,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01,s2,s3]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.bi,h.pay.pos,ut,av,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s01,s21,s26]
        · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases top with s0|⟨s0,s02⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,lm,la,g,cg,y,s0]
      · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,lb,g,cg,y,s02]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]

theorem rateG256_1x53:Rules53 .g 256 ⟨1993730114,1001339608,-1180924445,382653989,599284139,-981937828,-245664495,0,40349049,0,5227101,174144171,-316595954,150,31046658,3073007,20536301⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change Zero45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,erz,t,l,x,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hr,re,ut,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change Far45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
    · rcases h.far1 hg fx t with x|x
      · rcases hf with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,ef,her,lf,t,y,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y,x]
    · rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
      · have y2: -9*H≤yT:=by linarith only [z2,y]
        linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,z2,y2,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,rb,h.cz,hs,lmu,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hs,rv,hL,lmu,x,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,l,x,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,hs,rv,l,x,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hs,rv,hL,hX,lmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,high.eq,la,g,y,t,x,s1]
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,high.eq,la,g,y,t,x,s1]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s12]
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hL,high.eq,la,g,y,t,x,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (84) with s2|s2
            · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s0,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.ha,h.q.he.2,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y]

theorem rateP256_0x53:Rules53 .p 256 ⟨2053900779,1026951139,-1156320481,421552813,539895006,-715418894,-291478146,0,51990398,390152165,5234802,34538271,-262889997,66457252,11556657,20360627,25930274⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,erz,kwz,t,l,x,y]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,erz,kwz,l,x,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.he.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hr,re,ut,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · rcases step53 e 0 with s1|s1
        · linarith only [lev,h.bi,h.q.hv.1,re,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s1]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
          · rcases step53 p (1159) with s3|s3
            · linarith only [lev,h.bi,h.pay.pole.1,ut,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s2,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01,s1,s3]
          · linarith only [lev,h.bi,h.q.hv.1,re,ut,ue,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s2]
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.he.1,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.hr,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,rb,h.q.hL,h.q.hX,erz,kwz,qz,y]
    · linarith only [lev,h.bi,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,ezr,kwz,t,x,y]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,rb,h.q.hL,h.q.hX,erz,kwz,qz,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.so,uv,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,her,lf,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,j,y]
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,uv,ur,ue,h.q.hc,h.pay.floor,h.cz,h.q.hX,ie,ef,her,lf,l,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,h.cz,h.q.hX,ef,her,t,l,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,ef,gr,her,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
    obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
    rcases h.step hg with g|g
    · specialize eqn g
      simp only [Mode53.spec,gSpec45,pSpec45] at eqn
      rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uk,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,hX,lmu,xmu,x,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.hv.2,h.q.hK,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    obtain ⟨rest,hb2,hb3,one,se⟩:=cost
    rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
    · specialize one g
      simp only [Main,Mode53.spec,gSpec45,pSpec45] at one
      rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,ut,uv,uk,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,hw,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (102) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,high.eq,lm,la,y,t,l,x,s1]
        · rcases splitGap53 h.q.hp (by decide) (102) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,high.eq,lm,la,y,t,l,x,s01,s1]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s12]
        · rcases splitGap53 h.q.hp (by decide) (102) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,high.eq,lm,la,y,t,l,x,s01,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s21,s26]
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s21,s26]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · rcases splitGap53 h.q.hp (by decide) (89) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s12]
        · rcases splitGap53 h.q.hp (by decide) (89) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,uv,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s1,s21,s26]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s01,s1]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1,s11,s15]
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · rcases splitGap53 h.q.hp (by decide) (84) with s2|s2
              · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01,s2]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
                · rcases step53 e 0 with s4|s4
                  · linarith only [lev,h.bi,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01,s1,s4]
                  · rcases step53 i 0 with s5|s5
                    · linarith only [lev,h.bi,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.eq,lm,g,y7,eq7,s0,s01,s1,s2,s4,s5]
                    · linarith only [lev,h.bi,ut,ay,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,lm,g,y7,eq7,s0,s01,s1,s2,s3,s5]
                · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,ya,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w5,lm,g,y7,eq7,s0,s01,s1,s3]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1,s11,s15]
          · rcases h.fix with s1|⟨s1,s11,s12⟩
            · linarith only [lev,h.q.hi,h.bi,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01,s1]
            · rcases splitGap53 h.q.hp (by decide) (84) with s2|s2
              · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01,s2]
              · rcases step53 e 0 with s3|s3
                · rcases splitGap53 h.q.hp (by decide) (85) with s4|s4
                  · linarith only [lev,h.bi,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s01,s3,s4]
                  · linarith only [lev,h.q.hi,h.bi,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w5,lm,g,y7,eq7,s01,s11,s4]
                · rcases h.uCases with s4|⟨s40,s41,s42,s43,s44⟩
                  · linarith only [lev,h.q.hi,h.bi,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,g,y7,eq7,s01,s11,s2,s3,s4]
                  · linarith only [lev,h.bi,h.q.hv.2,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w5,lm,g,y7,eq7,s01,s11,s42]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s1,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s1]
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s1,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s1]
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s1,s12]
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s01,s1]
      · rcases top with s1|⟨s1,s12⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hX,high.eq,lm,la,g,cg,y,s1,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases top with s0|⟨s0,s02,s03⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,um,ut,uv,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
      · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,high.eq,high.w2,lm,la,g,cg,y,s0,s02,s03,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,high.eq,high.w2,lm,la,g,cg,y,s0,s02,s03,s1]
        · rcases h.fix with s2|⟨s2,s21,s22⟩
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,h.cz,high.w5,lm,la,g,cg,y,s02,s03,s1,s11,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,av,h.cz,high.eq,high.w5,lm,la,g,cg,y,s02,s03,s1,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,high.eq,high.w2,lm,la,g,cg,y,s0,s02,s03,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]
