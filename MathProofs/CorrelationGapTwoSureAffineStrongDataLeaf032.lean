import MathProofs.CorrelationGapTwoSureAffineBoxCertificate
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem box0512:BoxBound ⟨(1/2:ℚ),(17/32:ℚ),(45/32:ℚ),(183/128:ℚ)⟩:=by
  apply leaf_sound ⟨(1/2:ℚ),(17/32:ℚ),(45/32:ℚ),(183/128:ℚ)⟩ [⟨(63/64:ℚ),((31/63:ℚ),(0:ℚ)),(some ⟨3,1,(64/315:ℚ)⟩),none⟩,
  ⟨(1:ℚ),((-3/2:ℚ),(251/128:ℚ)),(some ⟨3,3,(1:ℚ)⟩),none⟩]
  decide +kernel

theorem box0513:BoxBound ⟨(1/2:ℚ),(17/32:ℚ),(183/128:ℚ),(93/64:ℚ)⟩:=by
  apply leaf_sound ⟨(1/2:ℚ),(17/32:ℚ),(183/128:ℚ),(93/64:ℚ)⟩ [⟨(159/160:ℚ),((79/159:ℚ),(0:ℚ)),(some ⟨3,1,(32/159:ℚ)⟩),none⟩,
  ⟨(1:ℚ),((-3/2:ℚ),(127/64:ℚ)),(some ⟨3,3,(1:ℚ)⟩),none⟩]
  decide +kernel

theorem box0514:BoxBound ⟨(17/32:ℚ),(9/16:ℚ),(45/32:ℚ),(93/64:ℚ)⟩:=by
  apply leaf_sound ⟨(17/32:ℚ),(9/16:ℚ),(45/32:ℚ),(93/64:ℚ)⟩ [⟨(1:ℚ),((15/32:ℚ),(0:ℚ)),(some ⟨1,1,(1:ℚ)⟩),none⟩]
  decide +kernel

theorem box0515:BoxBound ⟨(1/2:ℚ),(9/16:ℚ),(93/64:ℚ),(3/2:ℚ)⟩:=by
  apply leaf_sound ⟨(1/2:ℚ),(9/16:ℚ),(93/64:ℚ),(3/2:ℚ)⟩ [⟨(1:ℚ),((1/2:ℚ),(0:ℚ)),(some ⟨1,1,(1:ℚ)⟩),none⟩]
  decide +kernel

theorem box0516:BoxBound ⟨(9/16:ℚ),(5/8:ℚ),(45/32:ℚ),(3/2:ℚ)⟩:=by
  apply leaf_sound ⟨(9/16:ℚ),(5/8:ℚ),(45/32:ℚ),(3/2:ℚ)⟩ [⟨(1:ℚ),((7/16:ℚ),(0:ℚ)),(some ⟨1,1,(1:ℚ)⟩),none⟩]
  decide +kernel

theorem box0517:BoxBound ⟨(5/8:ℚ),(3/4:ℚ),(21/16:ℚ),(3/2:ℚ)⟩:=by
  apply leaf_sound ⟨(5/8:ℚ),(3/4:ℚ),(21/16:ℚ),(3/2:ℚ)⟩ [⟨(1:ℚ),((3/8:ℚ),(0:ℚ)),(some ⟨1,1,(1:ℚ)⟩),none⟩]
  decide +kernel

theorem box0518:BoxBound ⟨(3/4:ℚ),(1:ℚ),(9/8:ℚ),(3/2:ℚ)⟩:=by
  apply leaf_sound ⟨(3/4:ℚ),(1:ℚ),(9/8:ℚ),(3/2:ℚ)⟩ [⟨(1:ℚ),((1/4:ℚ),(0:ℚ)),(some ⟨1,1,(1:ℚ)⟩),none⟩]
  decide +kernel
end
end MathProofs.TwoSureAffineEnvelope
