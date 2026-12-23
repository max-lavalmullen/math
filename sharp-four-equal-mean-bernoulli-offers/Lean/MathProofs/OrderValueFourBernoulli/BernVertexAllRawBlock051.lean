import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r01101001110 : BernAllVtxCert := (.splitZ (.vertex 1593834495) (.vertex 3757833215))
theorem AllVertexPart_r01101001110 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨175921860444160,211106232532992⟩,⟨140737488355328,175921860444160⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01101001110 _ (by decide +kernel)
#print axioms AllVertexPart_r01101001110
private def cert_AllVertexPart_r01101001111 : BernAllVtxCert := (.splitZ (.splitE (.splitP (.vertex 536344575) (.splitQ (.vertex 519830527) (.vertex 528217087))) (.splitP (.splitQ (.vertex 536870911) (.vertex 511178751)) (.splitQ (.vertex 519306239) (.vertex 528217087)))) (.vertex 2675703807))
theorem AllVertexPart_r01101001111 : eq4AllCover ⟨⟨105553116266496,140737488355328⟩,⟨175921860444160,211106232532992⟩,⟨175921860444160,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r01101001111 _ (by decide +kernel)
#print axioms AllVertexPart_r01101001111
end FourBernoulliIntervals
