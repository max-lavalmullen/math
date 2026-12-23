import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r011000001010 : BernAllVtxCert := (.splitE (.splitP .sym (.splitQ (.vertex 385349631) .sym)) (.splitP .sym (.splitQ (.vertex 385351679) .sym)))
theorem AllVertexPart_r011000001010 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000001010 _ (by decide +kernel)
#print axioms AllVertexPart_r011000001010
private def cert_AllVertexPart_r011000001011 : BernAllVtxCert := (.splitE (.vertex 376961023) (.splitP .sym (.vertex 376961023)))
theorem AllVertexPart_r011000001011 : eq4AllCover ⟨⟨35184372088832,70368744177664⟩,⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011000001011 _ (by decide +kernel)
#print axioms AllVertexPart_r011000001011
end FourBernoulliIntervals
