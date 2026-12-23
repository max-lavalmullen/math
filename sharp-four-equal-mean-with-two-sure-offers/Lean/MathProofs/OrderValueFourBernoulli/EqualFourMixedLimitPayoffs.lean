import MathProofs.OrderValueFourBernoulli.EqualFourMixtureCounterexample
namespace OrderValue
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def mixB (r : ℝ) : ℝ := (11-3*r)/5
def mixS (r : ℝ) : ℝ := (91-30*r)/67
def mixP (r : ℝ) : ℝ := (10*r-5)/23
def mixW (r : ℝ) : ℝ := (152*r-269)/335
def mixA (r : ℝ) : ℝ := 1-mixW r
def mixLim (r t : ℝ) : ℝ := max (mixA r+t) (1+(1-mixS r)*t)
theorem eq4_mixed_limit_H (r : ℝ) (hr : r^2=6) (hl : (2449489742:ℝ)/1000000000≤r) (hu : r≤(2449489743:ℝ)/1000000000) :
  h4F (eq4BernW (mixB r)) (mixLim r) eq4D eq4D=(((53:ℝ)/268)*r+((153:ℝ)/134)) := by
  have v0 : eq4D ((0:ℝ))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v1 : eq4D (eq4D ((0:ℝ)))=((1:ℝ)) := by
    rw [v0]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v2 : (eq4D (eq4D ((0:ℝ)))+eq4D (eq4D ((0:ℝ))))/2=((1:ℝ)) := by
    rw [v1]
    all_goals nlinarith only [hr]
  have v3 : (mixLim r) ((eq4D (eq4D ((0:ℝ)))+eq4D (eq4D ((0:ℝ))))/2)=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v2]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v4 : (mixLim r) ((0:ℝ))=((1:ℝ)) := by
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v5 : eq4D ((mixLim r) ((0:ℝ)))=((1:ℝ)) := by
    rw [v4]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v6 : (mixLim r) (eq4D ((0:ℝ)))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v0]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v7 : (eq4D ((mixLim r) ((0:ℝ)))+(mixLim r) (eq4D ((0:ℝ))))/2=(((15:ℝ)/67)*r+((55:ℝ)/67)) := by
    rw [v5,v6]
    all_goals nlinarith only [hr]
  have v8 : eq4D ((eq4D ((mixLim r) ((0:ℝ)))+(mixLim r) (eq4D ((0:ℝ))))/2)=(((15:ℝ)/67)*r+((55:ℝ)/67)) := by
    rw [v7]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v9 : ((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2=(((15:ℝ)/67)*r+((55:ℝ)/67)) := by
    rw [v6,v5]
    all_goals nlinarith only [hr]
  have v10 : eq4D (((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2)=(((15:ℝ)/67)*r+((55:ℝ)/67)) := by
    rw [v9]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v11 : ((mixLim r) ((eq4D (eq4D ((0:ℝ)))+eq4D (eq4D ((0:ℝ))))/2)+eq4D ((eq4D ((mixLim r) ((0:ℝ)))+(mixLim r) (eq4D ((0:ℝ))))/2)+eq4D (((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2))/3=(((20:ℝ)/67)*r+((51:ℝ)/67)) := by
    rw [v3,v8,v10]
    all_goals nlinarith only [hr]
  have v12 : (eq4BernW (mixB r)) (((mixLim r) ((eq4D (eq4D ((0:ℝ)))+eq4D (eq4D ((0:ℝ))))/2)+eq4D ((eq4D ((mixLim r) ((0:ℝ)))+(mixLim r) (eq4D ((0:ℝ))))/2)+eq4D (((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2))/3)=(((20:ℝ)/67)*r+((51:ℝ)/67)) := by
    rw [v11]
    unfold eq4BernW mixB
    rw [max_eq_left (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v13 : (eq4BernW (mixB r)) ((eq4D (eq4D ((0:ℝ)))+eq4D (eq4D ((0:ℝ))))/2)=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v2]
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v14 : (eq4BernW (mixB r)) ((0:ℝ))=((1:ℝ)) := by
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v15 : eq4D ((eq4BernW (mixB r)) ((0:ℝ)))=((1:ℝ)) := by
    rw [v14]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v16 : (eq4BernW (mixB r)) (eq4D ((0:ℝ)))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v0]
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v17 : (eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2=(((3:ℝ)/10)*r+((2:ℝ)/5)) := by
    rw [v15,v16]
    all_goals nlinarith only [hr]
  have v18 : eq4D ((eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2)=(((3:ℝ)/10)*r+((2:ℝ)/5)) := by
    rw [v17]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v19 : ((eq4BernW (mixB r)) (eq4D ((0:ℝ)))+eq4D ((eq4BernW (mixB r)) ((0:ℝ))))/2=(((3:ℝ)/10)*r+((2:ℝ)/5)) := by
    rw [v16,v15]
    all_goals nlinarith only [hr]
  have v20 : eq4D (((eq4BernW (mixB r)) (eq4D ((0:ℝ)))+eq4D ((eq4BernW (mixB r)) ((0:ℝ))))/2)=(((3:ℝ)/10)*r+((2:ℝ)/5)) := by
    rw [v19]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v21 : ((eq4BernW (mixB r)) ((eq4D (eq4D ((0:ℝ)))+eq4D (eq4D ((0:ℝ))))/2)+eq4D ((eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2)+eq4D (((eq4BernW (mixB r)) (eq4D ((0:ℝ)))+eq4D ((eq4BernW (mixB r)) ((0:ℝ))))/2))/3=(((2:ℝ)/5)*r+((1:ℝ)/5)) := by
    rw [v13,v18,v20]
    all_goals nlinarith only [hr]
  have v22 : (mixLim r) (((eq4BernW (mixB r)) ((eq4D (eq4D ((0:ℝ)))+eq4D (eq4D ((0:ℝ))))/2)+eq4D ((eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2)+eq4D (((eq4BernW (mixB r)) (eq4D ((0:ℝ)))+eq4D ((eq4BernW (mixB r)) ((0:ℝ))))/2))/3)=(((-18:ℝ)/335)*r+((671:ℝ)/335)) := by
    rw [v21]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v23 : (eq4BernW (mixB r)) (((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2)=(((15:ℝ)/67)*r+((55:ℝ)/67)) := by
    rw [v9]
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v24 : (mixLim r) ((eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2)=(((24:ℝ)/335)*r+((557:ℝ)/335)) := by
    rw [v17]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v25 : (eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v4]
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v26 : (mixLim r) ((eq4BernW (mixB r)) ((0:ℝ)))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v14]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v27 : ((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))+(mixLim r) ((eq4BernW (mixB r)) ((0:ℝ))))/2=(((351:ℝ)/670)*r+((74:ℝ)/335)) := by
    rw [v25,v26]
    all_goals nlinarith only [hr]
  have v28 : eq4D (((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))+(mixLim r) ((eq4BernW (mixB r)) ((0:ℝ))))/2)=(((351:ℝ)/670)*r+((74:ℝ)/335)) := by
    rw [v27]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v29 : ((eq4BernW (mixB r)) (((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2)+(mixLim r) ((eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2)+eq4D (((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))+(mixLim r) ((eq4BernW (mixB r)) ((0:ℝ))))/2))/3=(((183:ℝ)/670)*r+((302:ℝ)/335)) := by
    rw [v23,v24,v28]
    all_goals nlinarith only [hr]
  have v30 : eq4D (((eq4BernW (mixB r)) (((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2)+(mixLim r) ((eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2)+eq4D (((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))+(mixLim r) ((eq4BernW (mixB r)) ((0:ℝ))))/2))/3)=(((183:ℝ)/670)*r+((302:ℝ)/335)) := by
    rw [v29]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v31 : ((eq4BernW (mixB r)) (((mixLim r) ((eq4D (eq4D ((0:ℝ)))+eq4D (eq4D ((0:ℝ))))/2)+eq4D ((eq4D ((mixLim r) ((0:ℝ)))+(mixLim r) (eq4D ((0:ℝ))))/2)+eq4D (((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2))/3)+(mixLim r) (((eq4BernW (mixB r)) ((eq4D (eq4D ((0:ℝ)))+eq4D (eq4D ((0:ℝ))))/2)+eq4D ((eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2)+eq4D (((eq4BernW (mixB r)) (eq4D ((0:ℝ)))+eq4D ((eq4BernW (mixB r)) ((0:ℝ))))/2))/3)+eq4D (((eq4BernW (mixB r)) (((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2)+(mixLim r) ((eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2)+eq4D (((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))+(mixLim r) ((eq4BernW (mixB r)) ((0:ℝ))))/2))/3)+eq4D (((eq4BernW (mixB r)) (((mixLim r) (eq4D ((0:ℝ)))+eq4D ((mixLim r) ((0:ℝ))))/2)+(mixLim r) ((eq4D ((eq4BernW (mixB r)) ((0:ℝ)))+(eq4BernW (mixB r)) (eq4D ((0:ℝ))))/2)+eq4D (((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))+(mixLim r) ((eq4BernW (mixB r)) ((0:ℝ))))/2))/3))/4=(((53:ℝ)/268)*r+((153:ℝ)/134)) := by
    rw [v12,v22,v30]
    all_goals nlinarith only [hr]
  unfold h4F hF avgF pairF
  exact v31
theorem eq4_mixed_limit_R (r : ℝ) (hr : r^2=6) (hl : (2449489742:ℝ)/1000000000≤r) (hu : r≤(2449489743:ℝ)/1000000000) :
  r4F (eq4BernW (mixB r)) (mixLim r) eq4D eq4D=(((55:ℝ)/134)*r+((45:ℝ)/67)) := by
  have v0 : eq4D ((0:ℝ))=((1:ℝ)) := by
    unfold eq4D
    rw [max_eq_left (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v1 : eq4D (eq4D ((0:ℝ)))=((1:ℝ)) := by
    rw [v0]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v2 : (mixLim r) (eq4D (eq4D ((0:ℝ))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v1]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v3 : (eq4BernW (mixB r)) ((mixLim r) (eq4D (eq4D ((0:ℝ)))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v2]
    unfold eq4BernW mixB
    rw [max_eq_left (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v4 : (mixLim r) (eq4D ((0:ℝ)))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v0]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v5 : eq4D ((mixLim r) (eq4D ((0:ℝ))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v4]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v6 : (eq4BernW (mixB r)) (eq4D ((mixLim r) (eq4D ((0:ℝ)))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v5]
    unfold eq4BernW mixB
    rw [max_eq_left (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v7 : (mixLim r) ((0:ℝ))=((1:ℝ)) := by
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v8 : eq4D ((mixLim r) ((0:ℝ)))=((1:ℝ)) := by
    rw [v7]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v9 : eq4D (eq4D ((mixLim r) ((0:ℝ))))=((1:ℝ)) := by
    rw [v8]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v10 : (eq4BernW (mixB r)) (eq4D (eq4D ((mixLim r) ((0:ℝ)))))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v9]
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v11 : (eq4BernW (mixB r)) (eq4D (eq4D ((0:ℝ))))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v1]
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v12 : (mixLim r) ((eq4BernW (mixB r)) (eq4D (eq4D ((0:ℝ)))))=(((49:ℝ)/335)*r+((537:ℝ)/335)) := by
    rw [v11]
    unfold mixLim mixA mixW mixS
    rw [max_eq_left (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v13 : (eq4BernW (mixB r)) (eq4D ((0:ℝ)))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v0]
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v14 : eq4D ((eq4BernW (mixB r)) (eq4D ((0:ℝ))))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v13]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v15 : (mixLim r) (eq4D ((eq4BernW (mixB r)) (eq4D ((0:ℝ)))))=(((49:ℝ)/335)*r+((537:ℝ)/335)) := by
    rw [v14]
    unfold mixLim mixA mixW mixS
    rw [max_eq_left (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v16 : (eq4BernW (mixB r)) ((0:ℝ))=((1:ℝ)) := by
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v17 : eq4D ((eq4BernW (mixB r)) ((0:ℝ)))=((1:ℝ)) := by
    rw [v16]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v18 : eq4D (eq4D ((eq4BernW (mixB r)) ((0:ℝ))))=((1:ℝ)) := by
    rw [v17]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v19 : (mixLim r) (eq4D (eq4D ((eq4BernW (mixB r)) ((0:ℝ)))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v18]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v20 : (eq4BernW (mixB r)) ((mixLim r) (eq4D ((0:ℝ))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v4]
    unfold eq4BernW mixB
    rw [max_eq_left (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v21 : eq4D ((eq4BernW (mixB r)) ((mixLim r) (eq4D ((0:ℝ)))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v20]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v22 : (eq4BernW (mixB r)) (eq4D ((mixLim r) ((0:ℝ))))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v8]
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v23 : eq4D ((eq4BernW (mixB r)) (eq4D ((mixLim r) ((0:ℝ)))))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v22]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v24 : (mixLim r) ((eq4BernW (mixB r)) (eq4D ((0:ℝ))))=(((49:ℝ)/335)*r+((537:ℝ)/335)) := by
    rw [v13]
    unfold mixLim mixA mixW mixS
    rw [max_eq_left (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v25 : eq4D ((mixLim r) ((eq4BernW (mixB r)) (eq4D ((0:ℝ)))))=(((49:ℝ)/335)*r+((537:ℝ)/335)) := by
    rw [v24]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v26 : (mixLim r) (eq4D ((eq4BernW (mixB r)) ((0:ℝ))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v17]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v27 : eq4D ((mixLim r) (eq4D ((eq4BernW (mixB r)) ((0:ℝ)))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v26]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v28 : (eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v7]
    unfold eq4BernW mixB
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v29 : eq4D ((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ))))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v28]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v30 : eq4D (eq4D ((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))))=(((3:ℝ)/5)*r+((-1:ℝ)/5)) := by
    rw [v29]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v31 : (mixLim r) ((eq4BernW (mixB r)) ((0:ℝ)))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v16]
    unfold mixLim mixA mixW mixS
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v32 : eq4D ((mixLim r) ((eq4BernW (mixB r)) ((0:ℝ))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v31]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v33 : eq4D (eq4D ((mixLim r) ((eq4BernW (mixB r)) ((0:ℝ)))))=(((30:ℝ)/67)*r+((43:ℝ)/67)) := by
    rw [v32]
    unfold eq4D
    rw [max_eq_right (by nlinarith only [hr,hl,hu])]
    all_goals nlinarith only [hr]
  have v34 : ((eq4BernW (mixB r)) ((mixLim r) (eq4D (eq4D ((0:ℝ)))))+(eq4BernW (mixB r)) ((mixLim r) (eq4D (eq4D ((0:ℝ)))))+(eq4BernW (mixB r)) (eq4D ((mixLim r) (eq4D ((0:ℝ)))))+(eq4BernW (mixB r)) (eq4D (eq4D ((mixLim r) ((0:ℝ)))))+(eq4BernW (mixB r)) (eq4D ((mixLim r) (eq4D ((0:ℝ)))))+(eq4BernW (mixB r)) (eq4D (eq4D ((mixLim r) ((0:ℝ)))))+(mixLim r) ((eq4BernW (mixB r)) (eq4D (eq4D ((0:ℝ)))))+(mixLim r) ((eq4BernW (mixB r)) (eq4D (eq4D ((0:ℝ)))))+(mixLim r) (eq4D ((eq4BernW (mixB r)) (eq4D ((0:ℝ)))))+(mixLim r) (eq4D (eq4D ((eq4BernW (mixB r)) ((0:ℝ)))))+(mixLim r) (eq4D ((eq4BernW (mixB r)) (eq4D ((0:ℝ)))))+(mixLim r) (eq4D (eq4D ((eq4BernW (mixB r)) ((0:ℝ)))))+eq4D ((eq4BernW (mixB r)) ((mixLim r) (eq4D ((0:ℝ)))))+eq4D ((eq4BernW (mixB r)) (eq4D ((mixLim r) ((0:ℝ)))))+eq4D ((mixLim r) ((eq4BernW (mixB r)) (eq4D ((0:ℝ)))))+eq4D ((mixLim r) (eq4D ((eq4BernW (mixB r)) ((0:ℝ)))))+eq4D (eq4D ((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))))+eq4D (eq4D ((mixLim r) ((eq4BernW (mixB r)) ((0:ℝ)))))+eq4D ((eq4BernW (mixB r)) ((mixLim r) (eq4D ((0:ℝ)))))+eq4D ((eq4BernW (mixB r)) (eq4D ((mixLim r) ((0:ℝ)))))+eq4D ((mixLim r) ((eq4BernW (mixB r)) (eq4D ((0:ℝ)))))+eq4D ((mixLim r) (eq4D ((eq4BernW (mixB r)) ((0:ℝ)))))+eq4D (eq4D ((eq4BernW (mixB r)) ((mixLim r) ((0:ℝ)))))+eq4D (eq4D ((mixLim r) ((eq4BernW (mixB r)) ((0:ℝ))))))/24=(((55:ℝ)/134)*r+((45:ℝ)/67)) := by
    rw [v3,v6,v10,v12,v15,v19,v21,v23,v25,v27,v30,v33]
    all_goals nlinarith only [hr]
  unfold r4F pairF
  exact v34

#print axioms eq4_mixed_limit_H
#print axioms eq4_mixed_limit_R
end
end OrderValue
