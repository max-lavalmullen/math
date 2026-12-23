import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01100000001 : BernAllVtxCert := (.splitZ (.splitE (.splitP .sym (.splitQ (.vertex 385348607) .sym)) (.splitP .sym (.vertex 385349631))) (.vertex 376961023))
theorem AllVertexPart_r01100000001 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100000001 _ (by decide +kernel)
#print axioms AllVertexPart_r01100000001
private def cert_AllVertexPart_r01100000010 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.splitQ (.vertex 1459092479) (.vertex 385348607)) (.vertex 385088511)) (.splitP (.vertex 385350655) (.vertex 385088511))) (.vertex 385088511))
theorem AllVertexPart_r01100000010 : eq4AllCover ⟨⟨0,35184372088832⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01100000010 _ (by decide +kernel)
#print axioms AllVertexPart_r01100000010
end FourBernoulliIntervals
