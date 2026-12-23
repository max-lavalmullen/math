import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r11100000011 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.vertex 922222591) (.splitQ (.vertex 1459092479) (.vertex 385351679))) (.splitP (.vertex 1995964415) (.vertex 1459093503))) (.splitE (.vertex 385351679) (.splitP (.vertex 1995964415) (.vertex 1459093503))))
theorem AllVertexPart_r11100000011 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11100000011 _ (by decide +kernel)
#print axioms AllVertexPart_r11100000011
private def cert_AllVertexPart_r1110000010 : BernAllVtxCert := (.splitQ (.vertex 1727528959) (.splitZ (.splitE (.splitP .sym (.vertex 1995964415)) (.splitP .sym (.vertex 1727528959))) (.splitE (.vertex 922222591) (.vertex 653787135))))
theorem AllVertexPart_r1110000010 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110000010 _ (by decide +kernel)
#print axioms AllVertexPart_r1110000010
end FourBernoulliIntervals
