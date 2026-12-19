import ProximityPrize.SubmissionBinaryLower.Fork53
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rateA64_0x53:Rules53 .a 64 ⟨2079883421,1228480102,-1173462162,442635920,533087580,-975723200,-83831495,0,316239495,1187885821,5280513,56540342,-483340989,151795108,25963437,0,25299160⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,ez,ezr,erz,kwz,t,l,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ezr,erz,az,t,y,s01]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s1|s1
        · linarith only [lev,h.q.hi,h.bi,re,h.pay.pole.1,ue,ay,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s1]
        · rcases step53 e 0 with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
            · rcases step53 p (199) with s4|s4
              · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01,s3,s4]
              · linarith only [lev,h.q.hi,h.bi,re,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,t,y,s2,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ue,ya,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01,s3]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,ut,uv,ur,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,erz,ar,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.pay.pos,ur,ue,h.q.hc,rb,h.cz,h.q.hL,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s01]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.q.hL,erz,t,qz,y]
    · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,h.q.hL,erz,az,t,y]
    · rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,y,s0]
      · rcases h.z54 with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1]
        · rcases h.fix with s2|⟨s2,s21,s22⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,uv,av,uk,h.q.hc,h.cz,h.q.hL,kwz,y,s0,s1,s11,s2]
          · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,ez,t,y,s0,s1,s11,s21]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,y,s0,s1]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,ezr,kz,kwz,t,qz,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.cz,h.q.hL,ie,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,gr,lf,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,ie,her,lf,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,her,lf,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,hg,gr,lf,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ef,gr,lf,t,y]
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
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,ut,av,uk,h.q.hc,h.pay.floor,rb,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,hk,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,rb,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,hk,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,cm,rb,h.cz,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,ie,hk,rv,lmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,rv,l,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hs,hL,lmu,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,cm,rb,h.cz,hk,rv,lmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,cm,rb,h.cz,rv,g,y,s0,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,rb,h.cz,rv,hL,lmu,g,y,s0,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,rb,h.cz,hk,rv,y,s0,s1,s2,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,cm,rb,h.cz,rv,lmu,y,s0,s21]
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
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,uk,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,uk,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,lb,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,uk,ur,h.q.hc,cm,h.pay.floor,h.cz,high.eq,lm,la,lb,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (22) with s1|s1
          · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,s1]
        · rcases step53 e 0 with s1|s1
          · rcases splitGap53 h.q.hp (by decide) (22) with s2|s2
            · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,s0,s1]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · rcases splitGap53 h.q.hp (by decide) (22) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,s0,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,y,t,s12]
        · rcases splitGap53 h.q.hp (by decide) (22) with s1|s1
          · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,la,y,t,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (21) with s2|s2
            · rcases step53 e 0 with s3|s3
              · linarith only [lev,h.bi,h.q.ha,ut,av,h.q.hc,cm,h.cz,high.eq,high.w2,high.w5,lm,y,t,l,s01,s2,s3]
              · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.pay.pole.1,av,cm,h.cz,high.eq,high.w2,lm,g,y,t,l,s01,s1,s3]
            · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15,s16]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (20) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · rcases step53 e 0 with s3|s3
              · rcases splitGap53 h.q.hp (by decide) (21) with s4|s4
                · linarith only [lev,h.bi,h.q.ha,ut,av,h.q.hc,cm,h.cz,ie,high.eq,high.w2,lm,y,t,l,s01,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s4]
              · linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,high.eq,lm,g,y,t,l,s0,s01,s1,s2,s3]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s15,s16]
        · rcases h.fix with s1|⟨s1,s11,s12⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · linarith only [lev,h.q.hi,h.bi,av,cm,h.pay.floor,h.cz,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s11]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,high.w2,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,high.w2,high.w5,lm,la,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,high.eq,high.w2,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.cz,h.q.hL,hg,high.eq,high.w2,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,cm,h.cz,h.q.hL,high.eq,lm,la,lb,cg,y]

theorem rateA64_1x53:Rules53 .a 64 ⟨1289729926,978830679,-1155352520,461157982,499483714,-960641396,-102775583,0,241095766,0,5281657,107323215,-439495064,119612563,26171084,12940738,19935403⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,x,y]
    · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,ez,ezr,erz,kwz,t,l,x,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,t,y,s01]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s1|s1
        · rcases step53 p (199) with s2|s2
          · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.hr,re,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ezr,erz,t,y,s2]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ue,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s1]
      · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s01]
    · linarith only [lev,h.bi,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,h.pay.floor,rb,h.q.hL,h.q.hX,ezr,erz,t,qz,y]
    · linarith only [lev,h.bi,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ezr,erz,t,y]
    · rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,kwz,t,x,y,s0]
      · rcases h.z54 with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,av,uk,h.q.hc,h.cz,h.q.hL,ez,t,x,y,s0,s1,s11]
        · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,t,x,y,s0,s1]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,h.q.hX,ez,ezr,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.hK,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,uk,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,her,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,h.q.hX,ef,her,lf,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,her,t,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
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
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,uk,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,lmu,xmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,hk,rv,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s1|s1
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hk,l,x,y,g,s0,s2]
            · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.so,h.pay.pos,ut,ue,cm,h.cz,hk,hs,l,x,y,g,s2]
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,x,y,g,s0,s1,s2]
            · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.so,h.pay.pos,ut,ue,cm,h.cz,hk,hs,l,x,y,g,s2]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,ue,cm,h.cz,hk,rv,l,x,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,cm,h.pay.floor,h.cz,hs,hL,hX,lmu,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,hk,rv,lmu,xmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,xmu,g,y,s0,s1,s2]
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,rb,h.cz,hk,rv,hL,hX,g,y,s0,s1,s21]
          · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.cz,hk,xmu,y,s0,s1,s11,s2,s21,s3]
            · have s36:1≤e:=by have:=h.q.hi;omega
              have s37:=hv s3
              linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,ue,h.cz,hk,rv,xmu,y,s1,s11,s2,s21,s37]
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,hX,xmu,y,s0,s1,s21]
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
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,ut,uv,av,uk,ue,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.q.hs,h.pay.pos,ut,av,ue,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.b0,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.b0,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,high.eq,lm,la,y,l,x]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (20) with s2|s2
            · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · rcases step53 i 0 with s3|s3
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
                · rcases step53 a (0) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,h.q.hX,high.eq,high.w5,lm,g,y,t,l,s01,s1,s2,s5]
                  · linarith only [lev,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s3,s5]
                · linarith only [lev,h.bi,h.q.he.2,ut,ya,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1,s2,s3,s4]
              · linarith only [lev,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s2,s3]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,uv,av,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,hw,high.w2,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.b0,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,la,cg,y]

theorem rateE64_0x53:EvenRules53 64 ⟨2751788275,1366840823,-1462750691,679647319,536916096,-223998060,-702816498,22095511,189069882,36709158,5329838,0,150,0,0,0,0⟩:=by
  constructor
  · intro k r e w a H c b v i p T u h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
    rcases cost with t|t|t
    · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,erz,t]
    · linarith only [lev,h.bi,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,rb,erz,az,ar,t]
    · linarith only [lev,h.bi,h.q.hr,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,rb,erz,az,ar,t]
  · intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
    · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.so,h.pay.pos,h.pay.pole.1,un,ue,yn,h.q.hc,rb,hg,hw,s0]
    · linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,rb,hg,hw,s0]
  · intro k r e w a H G c b v i p T u h lev hb0 high
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    have hg:=high.hi
    have ie:=high.src
    obtain ⟨lm,la,lb⟩:=h.peak high
    have hw:r+1≤w:=high.hw
    rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
    · rcases splitGap53 h.q.hp (by decide) (25) with s1|s1
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,hg,high.eq,la,s0,s1]
      · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
        · rcases h.bucket hg with s3|⟨s3,s31⟩|⟨s3,s31⟩|⟨s3,s31⟩
          · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (1) with s4|s4
            · linarith only [lev,h.bi,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,ay,h.q.hc,high.w5,lm,la,lb,s1,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,s1,s2,s3,s4]
          · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,high.w2,high.w5,lm,la,lb,s1,s31]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,high.w5,lm,la,lb,s0,s3,s31]
          · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,high.w5,lm,la,lb,s0,s31]
        · rcases step53 e 0 with s3|s3
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,h.pay.pole.1,un,ya,h.q.hc,hg,high.eq,s0,s1,s2,s3]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,ay,h.q.hc,high.eq,s0,s1,s2,s3]
    · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · rcases splitGap53 h.q.hp (by decide) (22) with s4|s4
            · rcases step53 e 0 with s5|s5
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,lm,s0,s11,s2,s3,s6]
                · rcases step53 a (2) with s7|s7
                  · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w5,lm,s0,s11,s2,s3,s6,s7]
                  · linarith only [lev,h.bi,h.pay.pole.1,un,h.q.hc,cm,ie,high.w5,lm,s0,s11,s3,s4,s5,s6,s7]
              · rcases splitGap53 h.q.hp (by decide) (21) with s6|s6
                · linarith only [lev,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,lm,s0,s11,s2,s3,s5,s6]
                · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s7|s7
                  · linarith only [lev,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s5,s6,s7]
                  · linarith only [lev,h.bi,h.pay.pole.1,un,ya,cm,ie,high.w2,high.w5,lm,s0,s11,s2,s3,s4,s7]
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s5|s5
              · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s4,s5]
              · rcases step53 a (6) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s4,s5,s6]
                · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w5,lm,s0,s11,s2,s3,s5,s6]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s11,s2,s3,s31,s36]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,high.w5,lm,la,s0,s11,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,high.eq,high.w2,high.w5,lm,la,s2,s21]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,cm,high.w5,lm,la,s0,s11,s21]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
          · rcases step53 e 0 with s4|s4
            · rcases splitGap53 h.q.hp (by decide) (22) with s5|s5
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
                · linarith only [lev,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,lm,s0,s11,s2,s3,s4,s6]
                · rcases step53 a (2) with s7|s7
                  · rcases splitGap53 h.q.hp (by decide) (21) with s8|s8
                    · linarith only [lev,h.bi,h.pay.pole.1,un,ya,cm,ie,high.w2,high.w5,lm,s0,s11,s2,s4,s6,s8]
                    · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s6,s7,s8]
                  · linarith only [lev,h.bi,h.pay.pole.1,un,h.q.hc,ie,high.eq,high.w5,lm,s0,s11,s3,s4,s5,s6,s7]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
                · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s5,s6]
                · rcases step53 a (6) with s7|s7
                  · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s5,s6,s7]
                  · rcases splitGap53 h.q.hp (by decide) (23) with s8|s8
                    · linarith only [lev,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s4,s6,s7,s8]
                    · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with s9|s9
                      · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s8,s9]
                      · rcases step53 p (104) with s10|s10
                        · rcases splitGap53 h.q.hp (by decide) (24) with sLast|sLast
                          · linarith only [lev,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s4,s9,s10,sLast]
                          · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,cm,ie,high.w2,high.w5,lm,s0,s11,s2,s3,s9,sLast]
                        · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,un,ya,cm,ie,high.eq,high.w5,lm,s0,s2,s3,s9,s10]
            · rcases splitGap53 h.q.hp (by decide) (21) with s5|s5
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
                · linarith only [lev,h.bi,h.q.hv.2,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,lm,s0,s11,s2,s3,s6]
                · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pole.1,un,ya,cm,high.w5,lm,s0,s11,s2,s3,s5,s6]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
                · rcases step53 i 0 with s7|s7
                  · linarith only [lev,h.bi,h.pay.pole.1,un,ay,cm,ie,high.w5,lm,s0,s11,s2,s3,s4,s5,s7]
                  · linarith only [lev,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s4,s5,s6,s7]
                · rcases splitGap53 h.q.hp (by decide) (22) with s7|s7
                  · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pole.1,un,ya,cm,high.eq,high.w5,s0,s11,s2,s3,s6,s7]
                  · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with s8|s8
                    · linarith only [lev,h.bi,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s4,s7,s8]
                    · rcases step53 a (8) with s9|s9
                      · linarith only [lev,h.bi,h.pay.pole.1,un,cm,ie,high.eq,high.w5,s0,s11,s2,s3,s4,s7,s8,s9]
                      · rcases splitGap53 h.q.hp (by decide) (23) with s10|s10
                        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pole.1,un,cm,high.eq,high.w5,s0,s11,s2,s3,s8,s9,s10]
                        · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.w5,s0,s11,s2,s3,s4,s8,s10]
          · have s36:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.bi,h.q.hv.2,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w2,high.w5,s0,s11,s2,s3,s31]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,high.w5,lm,la,s0,s11,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,high.eq,high.w2,high.w5,lm,la,s2,s21]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,cm,high.w5,lm,la,s0,s11,s21]
      · rcases h.fix with s2|⟨s2,s21,s22⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,cm,high.w2,high.w5,lm,la,s0,s1,s2]
        · rcases h.bucket hg with s3|⟨s3,s31⟩|⟨s3,s31⟩|⟨s3,s31⟩
          · linarith only [lev,h.q.hi,h.bi,un,ay,cm,h.pay.floor,ie,high.eq,high.w2,high.w5,lm,s0,s11,s21,s3]
          · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,h.q.hc,high.w2,high.w5,lm,la,lb,s0,s1,s31]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,high.eq,high.w2,high.w5,lm,la,s1,s3,s31]
          · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,un,yn,cm,h.pay.floor,high.w2,high.w5,lm,la,lb,s1,s31]
      · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.pay.pos,h.pay.pole.1,un,ay,cm,ie,high.eq,high.w5,lm,s0,s11,s2]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,h.q.hc,high.w2,high.w5,lm,la,lb,s0,s21]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,high.eq,high.w2,high.w5,lm,la,s2,s21]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,un,yn,cm,high.w2,high.w5,lm,la,lb,s11,s21]

theorem rateF64_0x53:Rules53 .f 64 ⟨2055566249,945366767,-1159883174,397224910,567189938,-964414548,-157335408,0,175797485,1311205088,5217794,175551095,-403845998,150,27712585,0,9766527⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change ZeroP45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,az,t,y,s01]
      · rcases step53 e 0 with s1|s1
        · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ezr,erz,ar,t,y,s01,s1]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
          · rcases step53 p (199) with s3|s3
            · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01,s2,s3]
            · linarith only [lev,h.q.hi,h.bi,re,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,ezr,erz,t,y,s1,s3]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ue,ya,h.q.hc,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01,s2]
      · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,ezr,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,ezr,erz,az,t,y,s01]
    · have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
      rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kwz,low,y,s0]
      · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s1|s1
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,kwz,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,ez,kz,y,s0,s1]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change FarP45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩
    · rcases fx (by have:=h.q.hH;omega) with x|x
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,ut,av,uk,h.q.hc,h.cz,h.q.hL,hg,gr,lf,y,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,ie,her,lf,y,x]
    · rcases hp with a1|⟨a1,l⟩|a1
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,gr,her,t,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,hg,gr,lf,a1,l,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,ef,gr,lf,a1,y]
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
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,rv,lmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,uk,ur,h.q.hc,rb,h.cz,hg,hs,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,uk,ur,h.q.hc,rb,h.cz,hg,ie,rv,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,av,ur,h.q.hc,rb,h.cz,hg,hs,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,h.q.hc,rb,h.cz,hg,ie,hk,lmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,cm,rb,h.cz,hs,rv,l,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,rb,h.cz,ie,hs,hL,lmu,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,uk,ur,cm,rb,h.cz,ie,lmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,hs,rv,g,y,s0,s1,s2]
          · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,rb,h.cz,ie,rv,hL,lmu,g,y,s0,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.hK,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,rb,h.cz,rv,y,s0,s1,s2,s21]
          · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,cm,rb,h.cz,ie,rv,lmu,y,s0,s21]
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
      · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,uk,ur,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,lb,y,t]
      · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,uv,av,h.q.hc,h.cz,hg,high.eq,lm,la,lb,y,t,l]
      · rcases splitGap53 h.q.hp (by decide) (28) with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pole.1,uv,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,high.w2,lm,la,lb,y,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (22) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
        · rcases splitGap53 h.q.hp (by decide) (22) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · rcases splitGap53 h.q.hp (by decide) (22) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s0,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,s0,s01,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,y,t,s0,s12]
        · rcases splitGap53 h.q.hp (by decide) (22) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,la,g,y,t,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (21) with s2|s2
            · rcases step53 e 0 with s3|s3
              · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,ie,high.eq,high.w2,lm,g,y,t,l,s01,s2,s3]
              · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ut,av,cm,h.cz,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s3]
            · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,high.w2,high.w5,lm,la,g,y,t,l,s01,s11,s16]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases step53 i 0 with s2|s2
            · rcases splitGap53 h.q.hp (by decide) (21) with s3|s3
              · linarith only [lev,h.bi,h.q.ha,h.pay.pole.1,av,cm,h.cz,high.eq,high.w2,lm,g,y,t,l,s01,s1,s2,s3]
              · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,ie,high.eq,high.w5,lm,g,y,t,l,s0,s01,s1,s3]
            · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s16]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,high.w2,high.w5,lm,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pos,ut,av,cm,h.cz,ie,high.eq,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pole.1,uv,ur,h.cz,h.q.hL,ie,high.eq,high.w2,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.cz,h.q.hL,ie,high.eq,lm,la,lb,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.he.1,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,cm,h.cz,h.q.hL,ie,high.eq,lm,la,lb,cg,y]

theorem rateF64_1x53:Rules53 .f 64 ⟨2064777628,947475495,-1160104662,397492687,567106617,-964599004,-156609405,0,161953223,0,5281357,143596122,-387231959,150,26272928,2899118,9307165⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    change ZeroP45 _ _ _ _ _ at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
    · linarith only [lev,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,h.q.hc,h.cz,ezr,erz,kwz,t,l,x,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,t,y,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,rb,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s01]
    · have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
      rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kz,kwz,low,y,s0]
      · rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-2) with s1|s1
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,kwz,y,s0,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kz,y,s0,s1]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    obtain ⟨qf,fx⟩:=cost
    change FarP45 _ _ _ at qf
    rcases qf with ⟨t,y⟩|⟨t,y⟩
    · rcases fx (by have:=h.q.hH;omega) with x|x
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,x]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,her,lf,y,x]
    · rcases hp with a1|⟨a1,l⟩|a1
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,t,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,a1,l,y]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,a1,y]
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
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hk,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,av,ue,h.q.hc,h.pay.floor,h.cz,hg,hs,lmu,xmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,h.q.hc,h.cz,hg,hk,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hk,l,x,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,h.cz,hk,rv,l,x,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,cm,h.pay.floor,h.cz,hs,hL,hX,g,y,s0]
      · rcases nearDiv53 nuq with s1|⟨s1,s11⟩
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,hk,rv,lmu,xmu,g,y,s0,s1]
        · rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,xmu,g,y,s0,s1,s2]
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,rb,h.cz,hk,rv,hL,hX,g,y,s0,s1,s21]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,ue,h.cz,hk,rv,xmu,y,s1,s11,s2,s21]
          · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hk,rv,hL,hX,y,s0,s1,s21]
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
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,lm,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,av,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (20) with s2|s2
            · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s0,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s11,s15]
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,hw,high.w2,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,high.eq,hw,high.w2,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,lb,cg,y]

theorem rateG64_0x53:Rules53 .g 64 ⟨2021853774,867801583,-1125373564,376134316,559540749,-935674765,-249821242,0,35805986,1183446424,5257643,45894638,-293687546,150,26461843,775163,20612761⟩:=by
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
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,t,y,s01]
      · rcases step53 e 0 with s1|s1
        · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,ar,t,y,s01,s1]
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
          · rcases step53 p (199) with s3|s3
            · linarith only [lev,h.q.hi,h.bi,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s2,s3]
            · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pole.1,ut,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s2,s3]
          · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,ut,ue,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s0,s01,s2]
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s01]
    · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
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
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,gr,y,s0]
    · rcases h.far1 hg fx t with x|x
      · rcases hf with s0|s0
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uv,ur,h.q.hc,h.cz,h.q.hL,hg,ie,ef,lf,y,x,s0]
        · rcases splitGap53 h.q.hp (by decide) (35) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.bi,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,t,y,x,s0,s1,s2]
            · rcases splitGap53 h.q.hp (by decide) (34) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,t,y,x,s0,s2,s3]
              · rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
                · rcases h.vCases with s5|⟨s5,s51,s52,s53,s54,s55⟩
                  · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,av,cm,h.cz,h.q.hL,t,y,x,s0,s2,s3,s4,s5]
                  · have s56:1≤e:=by have:=h.q.hi;omega
                    linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0,s2,s3,s51]
                · linarith only [lev,h.q.hi,h.bi,h.so,ut,uv,uk,ur,h.cz,h.q.hL,ef,gr,lf,y,x,s2,s3,s4,s41]
                · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pole.1,uv,ur,ue,h.cz,h.q.hL,ef,gr,lf,y,x,s2,s3,s4,s41]
                · linarith only [lev,h.bi,h.so,h.pay.pole.1,uv,ur,ue,h.cz,h.q.hL,ef,gr,her,lf,y,x,s2,s3,s4,s41]
          · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,av,h.q.hc,cm,h.cz,h.q.hL,ie,t,y,x,s0,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,uv,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,lf,y,x]
    · rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
      · have y2: -9*H≤yT:=by linarith only [z2,y]
        linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ef,gr,lf,y2,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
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
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,cm,rb,h.cz,h.q.hL,hs,rv,hX,lmu,y,g,s0]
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
      · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,uk,ur,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,hw,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
      · rcases splitGap53 h.q.hp (by decide) (28) with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s3]
              · rcases splitGap53 h.q.hp (by decide) (29) with s4|s4
                · rcases step53 e 0 with s5|s5
                  · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s1,s3,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s0,s5]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s3]
              · rcases splitGap53 h.q.hp (by decide) (29) with s4|s4
                · rcases step53 e 0 with s5|s5
                  · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s1,s3,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s0,s11,s5]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,la,y,t,s11,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
              · rcases splitGap53 h.modT (by decide) (0) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,la,y,t,s0,s1,s2,s4]
                · rcases step53 a (0) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s2,s4,s5]
                  · rcases splitGap53 h.q.hp (by decide) (29) with s6|s6
                    · rcases step53 e 0 with s7|s7
                      · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s2,s4,s5,s6,s7]
                      · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,uv,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s0,s4,s7]
                    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,uv,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s4,s6]
              · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2,s3]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s22]
          · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
            · rcases step53 a (0) with s3|s3
              · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,g,y,t,s0,s3]
              · rcases splitGap53 h.q.hp (by decide) (29) with s4|s4
                · rcases step53 e 0 with s5|s5
                  · linarith only [lev,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,ie,high.eq,y,t,s1,s3,s4,s5]
                  · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s0,s11,s5]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,y,t,s11,s4]
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,y,t,s0,s1,s2]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · rcases splitGap53 h.q.hp (by decide) (22) with s0|s0
        · rcases step53 e 0 with s1|s1
          · linarith only [lev,h.bi,h.q.hv.1,h.q.ha,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,ie,high.eq,la,y,t,x,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s1]
        · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1]
          · rcases h.uCases with s2|⟨s20,s21,s22,s23,s24⟩
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,y,t,x,s0,s22]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (21) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,h.q.hX,ie,high.eq,high.w2,lm,g,y,t,l,s01,s1,s2]
            · rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
              · rcases splitGap53 h.q.hp (by decide) (20) with s4|s4
                · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s01,s2,s4]
                · linarith only [lev,h.bi,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w2,lm,g,y,t,l,s0,s01,s2,s3,s4]
              · have s36:1≤e:=by have:=h.q.hi;omega
                linarith only [lev,h.bi,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s2,s3,s35]
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hX,high.eq,high.w5,g,y,t,l,s0,s01,s1,s2,s4]
                · rcases step53 a (2) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w5,g,y,t,l,s0,s01,s1,s5]
                  · rcases splitGap53 h.q.hp (by decide) (22) with s6|s6
                    · rcases step53 e 0 with s7|s7
                      · linarith only [lev,h.bi,ut,h.q.hc,h.cz,h.q.hX,hg,ie,high.eq,lm,y,t,l,s0,s01,s2,s5,s6,s7]
                      · linarith only [lev,h.bi,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,g,y,t,l,s0,s01,s1,s2,s5,s7]
                    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,g,y,t,l,s0,s01,s5,s6]
              · rcases splitGap53 h.q.hp (by decide) (22) with s4|s4
                · linarith only [lev,h.q.hi,h.bi,ut,ya,cm,h.cz,h.q.hX,ie,high.w5,lm,g,y,t,l,s0,s01,s2,s3,s4]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ya,cm,h.cz,h.q.hX,ie,high.w2,high.w5,g,y,t,l,s0,s01,s3,s4]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s2,s21,s25,s26]
        · rcases splitGap53 h.q.hp (by decide) (24) with s1|s1
          · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
            · rcases splitGap53 h.q.hp (by decide) (21) with s3|s3
              · rcases step53 e 0 with s4|s4
                · linarith only [lev,h.bi,h.q.ha,ut,av,cm,h.cz,h.q.hX,ie,high.eq,high.w2,lm,g,y,t,l,s01,s3,s4]
                · rcases splitGap53 h.q.hp (by decide) (20) with s5|s5
                  · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,ut,av,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s01,s5]
                  · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
                    · rcases step53 i 0 with s7|s7
                      · rcases step53 a (0) with s8|s8
                        · linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s01,s2,s4,s5,s8]
                        · linarith only [lev,h.bi,ut,cm,h.cz,h.q.hX,high.w5,lm,g,y,t,l,s0,s01,s2,s3,s4,s7,s8]
                      · linarith only [lev,h.bi,ut,ay,cm,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s0,s01,s2,s4,s5,s6,s7]
                    · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,ya,cm,h.cz,h.q.hX,high.w5,lm,g,y,t,l,s0,s01,s2,s3,s6]
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s4|s4
                · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
                  · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,ay,cm,h.cz,h.q.hX,ie,high.eq,high.w5,g,y,t,l,s0,s01,s3,s5]
                  · rcases step53 a (2) with s6|s6
                    · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w5,g,y,t,l,s0,s01,s3,s6]
                    · rcases splitGap53 h.q.hp (by decide) (22) with s7|s7
                      · rcases step53 e 0 with s8|s8
                        · linarith only [lev,h.bi,ut,h.q.hc,h.cz,h.q.hX,hg,ie,high.eq,lm,y,t,l,s0,s01,s2,s6,s7,s8]
                        · linarith only [lev,h.bi,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01,s2,s3,s8]
                      · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01,s2,s7]
                · rcases splitGap53 h.q.hp (by decide) (22) with s5|s5
                  · rcases step53 e 0 with s6|s6
                    · linarith only [lev,h.bi,ut,ya,cm,h.cz,h.q.hX,ie,high.w5,lm,g,y,t,l,s0,s01,s2,s4,s5,s6]
                    · linarith only [lev,h.bi,ut,ya,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01,s2,s4,s6]
                  · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s0,s01,s2,s5]
            · have s26:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.bi,ut,cm,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,g,y,t,l,s01,s2,s21,s25,s26]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,uv,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s01,s1]
        · rcases splitGap53 h.q.hp (by decide) (21) with s1|s1
          · rcases step53 e 0 with s2|s2
            · linarith only [lev,h.bi,h.q.ha,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.eq,high.w2,lm,g,y,t,l,s01,s1,s2]
            · linarith only [lev,h.bi,av,cm,h.pay.floor,h.cz,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y,t,l,s01,s1,s2]
          · rcases h.fix with s2|⟨s2,s21,s22⟩
            · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.cz,h.q.hX,ie,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
              · linarith only [lev,h.q.hi,h.bi,cm,h.pay.floor,h.cz,h.q.hX,ie,high.eq,high.w5,lm,g,y,t,l,s01,s1,s21,s3]
              · rcases splitGap53 h.q.hp (by decide) (22) with s4|s4
                · rcases step53 e 0 with s5|s5
                  · linarith only [lev,h.bi,uv,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ie,high.eq,lm,y,t,l,s01,s21,s32,s4,s5]
                  · linarith only [lev,h.bi,h.pay.pos,uv,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s32,s5]
                · linarith only [lev,h.q.hi,h.bi,h.q.he.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ie,high.w2,high.w5,g,y,t,l,s01,s32,s4]
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pos,ut,av,cm,h.cz,h.q.hX,ie,high.eq,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.bi,h.q.he.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
          · linarith only [lev,h.bi,h.q.he.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01]
        · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8,s01]
          · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8,s01]
          · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y,ge8,s01]
          · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y,ge8,s01]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases top with s0|⟨s0,s02⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s02]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases top with s0|⟨s0,s02,s03⟩|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.cz,high.w2,lm,la,g,cg,y,s0,s02,s03]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]

theorem rateG64_1x53:Rules53 .g 64 ⟨1444213772,973565515,-1170833015,393206199,580358116,-973564015,-249678863,0,18820711,0,5224816,149206027,-299731521,150,27359780,2247387,20693510⟩:=by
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
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · rcases h.noGPay with s1|⟨s1,s11⟩|s1
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01,s1]
        · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1,s11]
        · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
          · rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
            · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s4|s4
              · rcases step53 p (199) with s5|s5
                · linarith only [lev,h.bi,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s01,s2,s4,s5]
                · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.pay.pole.1,ue,ay,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s4,s5]
              · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pole.1,ut,ue,ya,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01,s1,s4]
            · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s1,s3]
          · obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
            linarith only [lev,h.bi,re,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,t,y,s01,s1,s27,s28]
      · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s01]
    · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,av,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,kwz,t,y]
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
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,her,y,s0]
    · rcases h.far1 hg fx t with x|x
      · rcases hf with s0|s0
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,h.q.hc,cm,h.cz,h.q.hL,ef,her,lf,t,y,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,her,t,y,x,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y,x]
    · rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
      · have y2: -9*H≤yT:=by linarith only [z2,y]
        linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hX,ef,gr,her,lf,z2,y2,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,lf,z3,y]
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
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hs,rv,lmu,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hs,rv,hL,lmu,x,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,g,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with s1|s1
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hk,l,x,y,g,s0,s2]
            · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.so,h.pay.pos,ut,ue,cm,h.cz,hk,hs,l,x,y,g,s2]
          · rcases step53 w (0) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pole.1,ue,ya,cm,h.pay.floor,h.cz,hk,l,x,y,g,s0,s1,s2]
            · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,re,h.so,h.pay.pos,ut,ue,cm,h.cz,hk,hs,l,x,y,g,s2]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,hs,l,x,y,g,s07,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,ue,cm,h.pay.floor,h.cz,hs,rv,l,x,y,g,s01,s1]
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
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.q.hs,h.pay.pos,h.pay.pole.1,ut,ue,h.q.hc,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x]
      · linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.q.hs,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,lm,la,y,t,l]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases splitGap53 h.q.hp (by decide) (28) with s1|s1
          · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,la,y,t,s1]
        · rcases splitGap53 h.q.hp (by decide) (28) with s1|s1
          · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,la,y,t,s1]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s0]
        · rcases splitGap53 h.q.hp (by decide) (28) with s1|s1
          · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,la,y,t,s1]
      · linarith only [lev,h.q.hi,h.b0,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.b0,h.q.hv.1,h.q.he.2,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases splitGap53 h.q.hp (by decide) (20) with s2|s2
            · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s0,s01,s1,s2]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
        · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
          · rcases step53 i 0 with s2|s2
            · rcases splitGap53 h.q.hp (by decide) (21) with s3|s3
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
                · rcases splitGap53 h.q.hp (by decide) (20) with s5|s5
                  · linarith only [lev,h.bi,h.q.ha,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s2,s5]
                  · rcases step53 a (0) with s6|s6
                    · linarith only [lev,h.q.hi,h.bi,ut,av,cm,h.cz,h.q.hX,high.eq,high.w5,lm,g,y,t,l,s01,s1,s5,s6]
                    · linarith only [lev,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.w5,lm,g,y,t,l,s0,s01,s1,s2,s3,s6]
                · linarith only [lev,h.bi,h.q.he.2,ut,ya,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s0,s01,s1,s2,s4]
              · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,uv,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s3]
            · rcases splitGap53 h.q.hp (by decide) (21) with s3|s3
              · rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
                · rcases splitGap53 h.q.hp (by decide) (20) with s5|s5
                  · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s5]
                  · linarith only [lev,h.bi,h.q.he.2,ut,ay,cm,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s0,s01,s1,s2,s4,s5]
                · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,ya,cm,h.cz,h.q.hX,high.w5,lm,g,y,t,l,s0,s01,s1,s3,s4]
              · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,uv,cm,h.cz,h.q.hX,high.w2,high.w5,lm,g,y,t,l,s01,s1,s3]
          · have s16:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,cm,h.cz,h.q.hX,high.eq,high.w2,high.w5,g,y,t,l,s01,s1,s11,s15]
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,uv,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l,s0,s01]
        · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.eq,lm,g,y,t,l,s01]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y7,eq7,s0,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases top with s0|⟨s0,s02⟩|s0
      · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,uv,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,av,h.pay.floor,h.cz,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s0,s02]
      · rcases h.m54 high with ⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0,s11]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s1,s11]
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,uv,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0,s1,s11]
        · rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
          · rcases step53 i 0 with s3|s3
            · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,h.pay.pole.1,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,g,cg,y,s0,s11,s2,s3]
            · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,cg,y,s0,s3]
          · have s26:1≤e:=by have:=h.q.hi;omega
            linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,g,cg,y,s0,s2,s21,s25]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,uv,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,uv,av,ue,h.cz,high.w5,lm,la,g,cg,y,s01,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s01,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s1]
        · linarith only [lev,h.q.hi,h.q.he.2,h.pay.pole.1,ut,uv,av,ue,h.pay.floor,h.cz,high.w5,lm,la,g,cg,y,s01,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s01,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.q.he.2,h.pay.pos,ut,uv,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0,s01,s1]
        · linarith only [lev,h.b0,h.q.he.2,h.pay.pos,ut,uv,av,ue,h.pay.floor,h.cz,high.w5,lm,la,cg,y,s01,s1,s12,s13]
        · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pos,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,y,s0,s01,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,av,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s1]
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,high.w5,lm,la,g,cg,y,s01,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pole.1,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.pay.pole.1,uv,av,ue,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y]

theorem rateP64_0x53:Rules53 .p 64 ⟨2034981359,932101252,-1140055064,417795740,530106155,-712042204,-286292703,0,62736011,924251820,5232105,34864782,-263673476,8361706,15265441,15743625,25896832⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.bi,h.q.hK,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,erz,kwz,t,l,x,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,ez,erz,kwz,l,x,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.he.1,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.hr,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.2,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ur,ue,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hr,h.q.he.1,h.pay.pos,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.he.1,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,t,y,s0,s01]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.hr,h.pay.pos,h.pay.pole.1,ut,uk,ur,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,ezr,kwz,t,x,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.q.hL,h.q.hX,ez,erz,kwz,t,qz,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kz,kwz,t,y]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.so,uk,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pole.1,ut,av,uk,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,gr,lf,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,ur,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,ef,gr,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,gr,her,j,y,s0]
    · rcases hf with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,ur,h.q.hc,h.pay.floor,h.cz,h.q.hX,hg,ie,ef,her,lf,l,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hX,ie,ef,gr,her,l,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.1,h.pay.pole.1,uv,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,hg,ie,hw,ef,gr,t,y]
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
        · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,rb,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.hr,h.q.ha,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,cm,rb,h.cz,hs,rv,hX,lmu,xmu,y,g,s0]
        · linarith only [lev,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ur,h.q.hc,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.hr,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,l,x,y,g]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.ha,h.q.he.1,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,ie,hs,y,s0]
      · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,h.pay.pole.1,uk,ur,h.q.hc,rb,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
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
      · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.pay.floor,h.cz,hg,high.eq,la,lb,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,um,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · rcases step53 e 0 with s1|s1
          · rcases splitGap53 h.q.hp (by decide) (22) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s2]
          · rcases splitGap53 h.q.hp (by decide) (22) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s1,s2]
            · linarith only [lev,h.q.hi,h.bi,h.so,h.pay.pos,ut,uv,av,h.q.hc,h.cz,h.q.hL,high.eq,lm,la,y,t,x,s1,s2]
        · rcases splitGap53 h.q.hp (by decide) (22) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · rcases splitGap53 h.q.hp (by decide) (22) with s2|s2
            · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s0,s2]
            · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1,s2]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.1,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,y,t,x,s12]
        · rcases splitGap53 h.q.hp (by decide) (22) with s1|s1
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.ha,h.q.he.1,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,ie,high.eq,g,y,t,x,s0,s1]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.he.1,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · linarith only [lev,h.q.hi,h.bi,ut,cm,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01,s1]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.bi,ut,av,cm,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01,s1,s15,s16]
          · rcases h.fix with s1|⟨s1,s11,s12⟩
            · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01,s1]
            · linarith only [lev,h.q.hi,h.bi,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.eq,high.w2,high.w5,lm,g,y7,eq7,s01,s11]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ie,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.q.hs,h.so,ut,uv,av,h.cz,high.w5,lm,la,g,cg,y,s01,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s01,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.bi,h.q.he.1,h.q.hs,h.so,h.pay.pos,ut,uv,ur,h.cz,high.w5,lm,la,g,cg,y,s01,s12,s13]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s01,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,h.cz,h.q.hL,h.q.hX,high.eq,lm,la,g,cg,y,s0,s01,s1]
        · linarith only [lev,h.bi,h.q.he.1,h.pay.pos,ut,uv,av,h.pay.floor,h.cz,high.w2,high.w5,lm,la,lb,g,cg,y,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s0,s1]
      · rcases top with s1|⟨s1,s12,s13⟩|s1
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,lm,la,g,cg,y,s01,s1]
        · linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,ur,h.cz,high.w2,high.w5,lm,la,g,cg,y,s01,s12,s13]
        · linarith only [lev,h.q.hi,h.bi,h.q.he.1,h.so,h.pay.pos,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,s1]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.he.1,h.so,h.pay.pos,ut,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,lb,cg,y]

theorem rateP64_1x53:Rules53 .p 64 ⟨2022907719,851465630,-1129442467,416087932,522975737,-939063369,-298171547,0,55152520,0,5232265,35401005,-230797709,25439045,7785832,17996460,25517560⟩:=by
  constructor
  · intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
    simp only [Mode53.zero,Zero,Mode53.spec] at cost
    rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
    · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,ezr,erz,t,l,x,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,ez,erz,kwz,l,x,qz,y]
    · rcases h.z54 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,re,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,um,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,re,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.he.2,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,ar,t,y,s0,s01]
      · linarith only [lev,h.bi,h.q.he.2,re,h.q.hs,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,erz,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,re,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,ezr,erz,az,ar,t,y,s01]
      · linarith only [lev,h.bi,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,ezr,erz,az,t,y,s0,s01]
    · linarith only [lev,h.bi,h.q.hK,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,erz,kwz,t,qz,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.pay.pos,ut,uk,ue,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,erz,az,ar,t,y]
    · linarith only [lev,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,ez,ezr,kwz,t,x,y]
    · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.q.hL,h.q.hX,ez,erz,kwz,t,qz,y]
    · rcases splitGap53 h.q.hp (by decide) (15) with s0|s0
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uk,h.q.hc,h.cz,h.q.hL,h.q.hX,ez,kz,kwz,t,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,h.q.hc,h.pay.floor,h.cz,h.q.hL,h.q.hX,kwz,az,y,s0]
  · intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
    obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
    norm_num [Level53] at lev
    simp only [Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
    obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
    simp only [Mode53.far,Mode53.spec] at cost
    rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
    · rcases hf with s0|s0
      · linarith only [lev,h.bi,h.q.hv.2,h.q.hK,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,cm,h.cz,h.q.hL,h.q.hX,her,lf,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,uk,ue,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,her,y,s0]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,j,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,cm,h.cz,h.q.hX,ef,gr,her,t,l,y]
    · linarith only [lev,h.q.hi,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.so,h.pay.pole.1,uv,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,ef,gr,her,t,y]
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
        · linarith only [lev,h.q.hi,h.bi,h.q.ha,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,hg,hs,hX,lmu,t,y,s0]
        · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,hs,rv,lmu,xmu,t,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ue,h.q.hc,h.cz,hg,hs,xmu,t,l,y,s0]
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,h.cz,hg,hs,rv,xmu,t,l,y,s0]
      · rcases nu with s0|s0
        · linarith only [lev,h.bi,h.q.ha,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,rb,h.cz,hs,rv,lmu,xmu,x,y,g,s0]
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,cm,rb,h.cz,hs,rv,lmu,xmu,t,y,s0]
      · rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
        · linarith only [lev,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,un,ue,cm,rb,h.cz,hs,l,x,y,g,s0]
        · have s06:1≤e:=by have:=h.q.hi;omega
          have s07:=hv s0
          linarith only [lev,h.q.hi,h.bi,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,cm,h.cz,hs,rv,l,x,y,g,s07]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      rcases nu with s0|s0
      · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,h.q.hs,h.so,h.pay.pos,h.pay.pole.1,uv,h.q.hc,rb,h.cz,h.q.hL,h.q.hX,hg,hs,y,s0]
      · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,re,h.so,h.pay.pos,h.pay.pole.1,ue,h.q.hc,h.cz,hs,rv,hX,lmu,xmu,g,y,s0]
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
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,ut,uv,uk,h.q.hc,h.pay.floor,h.cz,hg,high.eq,lm,la,y,t,l,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hX,hg,high.eq,la,y,t,l]
      · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.q.hs,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,h.q.hL,h.q.hX,hg,high.eq,la,y,t]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,um,ut,h.q.hc,h.cz,hg,high.eq,la,y,t,l,x,s0]
      · rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
        · rcases h.uCases with s1|⟨s10,s11,s12,s13,s14⟩
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0,s1]
          · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,av,h.q.hc,h.cz,h.q.hL,hg,high.eq,la,y,t,x,s12]
        · linarith only [lev,h.q.hi,h.bi,h.q.hv.1,h.q.he.2,h.so,h.pay.pos,ut,h.q.hc,h.cz,h.q.hL,hg,high.eq,lm,la,y,t,x,s0]
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hX,high.w2,high.w5,lm,la,g,y,t,l]
      · rcases se g t with ⟨eq7,y7⟩|ge8
        · simp only at y7
          rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,av,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01]
          · rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
            · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s0,s01,s1]
            · have s16:1≤e:=by have:=h.q.hi;omega
              linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,ut,cm,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,g,y7,eq7,s01,s1,s11,s15]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.he.2,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,g,y7,eq7,s01]
          · linarith only [lev,h.bi,h.q.hv.2,h.q.ha,h.q.he.2,ut,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,g,y7,eq7,s01]
        · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,ut,uv,av,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,y,ge8]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb2 g
      rcases h.m54 high with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01⟩
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,av,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0,s01]
      · linarith only [lev,h.q.hi,h.bi,h.q.he.2,h.so,h.pay.pos,ut,h.cz,h.q.hL,h.q.hX,high.eq,high.w2,high.w5,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      have top:=hb3 g
      rcases top with s0|⟨s0,s02,s03⟩|s0
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w5,lm,la,g,cg,y,s0]
      · linarith only [lev,h.bi,h.q.he.2,h.so,h.pay.pos,h.pay.pole.1,uv,ue,h.pay.floor,h.cz,high.w2,high.w5,lm,la,g,cg,y,s02,s03]
      · linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,ut,uv,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,g,cg,y,s0]
    · have y:=rest (by have:=h.q.hH;omega)
      simp only [Mode53.spec,gSpec45,pSpec45] at y
      linarith only [lev,h.bi,h.q.he.2,h.pay.pos,h.pay.pole.1,uv,ue,h.q.hc,cm,h.pay.floor,h.cz,h.q.hL,h.q.hX,high.w2,high.w5,lm,la,cg,y]
