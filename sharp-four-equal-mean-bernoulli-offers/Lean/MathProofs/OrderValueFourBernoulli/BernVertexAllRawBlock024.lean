import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011000010011 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.splitZ (.vertex 527693823) (.vertex 528218111)) .sym)) (.splitP .sym (.splitQ (.splitZ (.vertex 527955967) (.vertex 528480255)) .sym)))
theorem AllVertexPart_r011000010011 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨105553116266496,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000010011 _ (by decide +kernel)
#print axioms AllVertexPart_r011000010011
private def cert_AllVertexPart_r011000010100 : BernAllVtxCert := (.vertex 519306239)
theorem AllVertexPart_r011000010100 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨70368744177664,105553116266496⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000010100 _ (by decide +kernel)
#print axioms AllVertexPart_r011000010100
end FourBernoulliIntervals
