import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r0110100000 : BernAllVtxCert := (.splitQ (.splitZ (.splitE (.splitP (.vertex 1995964415) (.vertex 1459093503)) (.vertex 1995964415)) (.splitE (.splitP (.vertex 1995964415) (.vertex 385351679)) (.vertex 1995964415))) (.vertex 922220543))
theorem AllVertexPart_r0110100000 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨140737488355328,175921860444160⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110100000 _ (by decide +kernel)
#print axioms AllVertexPart_r0110100000
private def cert_AllVertexPart_r0110100001 : BernAllVtxCert := (.splitQ (.vertex 1459092479) (.vertex 385348607))
theorem AllVertexPart_r0110100001 : eq4AllCover ⟨⟨70368744177664,105553116266496⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r0110100001 _ (by decide +kernel)
#print axioms AllVertexPart_r0110100001
private def cert_AllVertexPart_r011010001 : BernAllVtxCert := (.splitP (.splitQ (.vertex 1995964415) (.vertex 922220543)) (.splitQ (.vertex 1459092479) (.splitZ (.vertex 385351679) (.vertex 385348607))))
theorem AllVertexPart_r011010001 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r011010001 _ (by decide +kernel)
#print axioms AllVertexPart_r011010001
end FourBernoulliIntervals
